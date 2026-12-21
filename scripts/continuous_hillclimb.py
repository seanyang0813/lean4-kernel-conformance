#!/usr/bin/env python3
"""Continuous, self-cleaning, disk-bounded N-way differential hill-climb verifier.

Runs 3 compute waves across any configured set of Lean 4 NDJSON checkers:
  Wave 1: Cross-corpus differential sweep over deduplicated small/medium `.ndjson` seeds.
  Wave 2: Adaptive UCB1 + epsilon-greedy hill-climb mutation + EMI metamorphic loop.
  Wave 3: Periodic streaming prefix-slice harvesting from large real-world corpora.

Strict disk hygiene:
  - All temporary files live under `<out-dir>/scratch/` and are unlinked in `finally:`.
  - Periodic janitor cleans any stale scratch file older than 60s.
  - Deduplicates findings across restarts; auto-shrinks only high-value findings under
    strict `--max-findings-mb` and `--max-repros` caps.
  - Writes atomic `<out-dir>/status.json` heartbeats for ultra-low-token monitoring.
"""

from __future__ import annotations

import argparse
import collections
import concurrent.futures
import copy
import hashlib
import json
import math
import os
import pathlib
import random
import shlex
import shutil
import signal
import sys
import tempfile
import threading
import time
from typing import Callable, Deque, Dict, List, Optional, Sequence, Set, Tuple

SCRIPT_DIR = pathlib.Path(__file__).resolve().parent
ROOT = SCRIPT_DIR.parent
sys.path.insert(0, str(SCRIPT_DIR))

from fuzz_differential import (  # noqa: E402
    DECL_KEYS,
    _dump_lines,
    _parse_lines,
    mut_inductive_recursor,
    mut_reduction_defeq,
    mut_representation_shortcuts,
    mut_universe_algebra,
)
from nway_oracle import OracleSpec, RunResult, discover_oracles, run_oracle  # noqa: E402
from shrinker import gc_unused_records, save_regression, shrink_ndjson  # noqa: E402


# ---------------------------------------------------------------------------
# Additional Targeted PL Mutators & EMI Perturbations
# ---------------------------------------------------------------------------


def _next_id(objs: Sequence[dict], key: str) -> int:
    mx = 0
    for o in objs:
        if key in o and isinstance(o[key], int) and o[key] > mx:
            mx = o[key]
    return mx + 1


def _is_decl(obj: dict) -> bool:
    return any(k in obj for k in DECL_KEYS)


def mut_ind_dup_level_param(objs: List[dict], rng: random.Random) -> Optional[str]:
    """Duplicate a universe levelParam on an inductive or def/thm."""
    cands = []
    for i, o in enumerate(objs):
        for k in ("def", "thm", "axiom", "opaque"):
            if k in o and o[k].get("levelParams"):
                cands.append((i, k))
        if "inductive" in o and o["inductive"].get("types"):
            if any(t.get("levelParams") for t in o["inductive"]["types"]):
                cands.append((i, "inductive"))
    if not cands:
        # Fallback: inject a duplicate param from any existing name id
        name_ids = [o["in"] for o in objs if "in" in o and isinstance(o["in"], int)]
        decl_idxs = [i for i, o in enumerate(objs) if any(k in o for k in ("def", "thm", "axiom"))]
        if not name_ids or not decl_idxs:
            return None
        i = rng.choice(decl_idxs)
        for k in ("def", "thm", "axiom"):
            if k in objs[i]:
                nid = rng.choice(name_ids)
                objs[i][k]["levelParams"] = [nid, nid]
                return "ind:dup_level_param"
        return None
    i, k = rng.choice(cands)
    if k == "inductive":
        ind = objs[i]["inductive"]
        for t in ind.get("types", []):
            lps = t.get("levelParams", [])
            if lps:
                t["levelParams"] = lps + [lps[0]]
                for c in ind.get("ctors", []):
                    if c.get("induct") == t["name"]:
                        c["levelParams"] = list(t["levelParams"])
                return "ind:dup_level_param"
        return None
    lps = objs[i][k]["levelParams"]
    objs[i][k]["levelParams"] = lps + [lps[0]]
    return "ind:dup_level_param"


def mut_ind_forged_rec_rhs_const(objs: List[dict], rng: random.Random) -> Optional[str]:
    """Tamper a recursor rule RHS to point to another existing constant/expr ID."""
    ind_idxs = [i for i, o in enumerate(objs) if "inductive" in o]
    expr_ids = [o["ie"] for o in objs if "ie" in o and ("const" in o or "lam" in o or "app" in o)]
    if not ind_idxs or not expr_ids:
        return None
    ind = objs[rng.choice(ind_idxs)]["inductive"]
    recs = [r for r in ind.get("recs", []) if r.get("rules")]
    if not recs:
        return None
    rec = rng.choice(recs)
    rule = rng.choice(rec["rules"])
    old_rhs = rule.get("rhs")
    alt = [eid for eid in expr_ids if eid != old_rhs]
    if not alt:
        return None
    rule["rhs"] = rng.choice(alt)
    return "ind:forged_rec_rhs_const"


def mut_red_proj_corrupt_target(objs: List[dict], rng: random.Random) -> Optional[str]:
    """Redirect a proj.struct to a natVal/strVal/non-struct expr ID."""
    proj_idxs = [i for i, o in enumerate(objs) if "ie" in o and "proj" in o]
    if not proj_idxs:
        return None
    non_struct = [
        o["ie"]
        for o in objs
        if "ie" in o and any(k in o for k in ("natVal", "strVal", "sort", "lam", "forallE"))
    ]
    if not non_struct:
        non_struct = [o["ie"] for o in objs if "ie" in o]
    if not non_struct:
        return None
    idx = rng.choice(proj_idxs)
    proj_ie = objs[idx]["ie"]
    # Prefer earlier expr ids to avoid cycles
    earlier = [eid for eid in non_struct if eid < proj_ie]
    target = rng.choice(earlier if earlier else non_struct)
    objs[idx]["proj"]["struct"] = target
    return "red:proj_corrupt_target"


def mut_red_dead_ill_typed_let(objs: List[dict], rng: random.Random) -> Optional[str]:
    """Wrap a declaration's value or type in an unused letE whose value mismatches its type."""
    last_ie_idx = max((i for i, o in enumerate(objs) if "ie" in o), default=-1)
    decl_idxs = [
        i for i, o in enumerate(objs) if i > last_ie_idx and any(k in o for k in ("def", "thm"))
    ]
    expr_ids = [o["ie"] for o in objs if "ie" in o]
    name_ids = [o["in"] for o in objs if "in" in o]
    if not decl_idxs or len(expr_ids) < 2:
        return None
    di = rng.choice(decl_idxs)
    k = "def" if "def" in objs[di] else "thm"
    d = objs[di][k]
    field = "value" if rng.random() < 0.6 else "type"
    body_id = d.get(field)
    if body_id is None:
        return None
    # Pick two distinct existing expr ids as mismatched (type, value)
    ty_id = rng.choice(expr_ids)
    val_id = rng.choice(expr_ids)
    if ty_id == val_id and len(expr_ids) > 1:
        val_id = expr_ids[(expr_ids.index(ty_id) + 1) % len(expr_ids)]
    new_ie = _next_id(objs, "ie")
    binder_name = rng.choice(name_ids) if name_ids else 0
    let_rec = {
        "ie": new_ie,
        "letE": {
            "name": binder_name,
            "type": ty_id,
            "value": val_id,
            "body": body_id,
            "nondep": rng.random() < 0.5,
        },
    }
    objs.insert(di, let_rec)
    d[field] = new_ie
    return "red:dead_ill_typed_let"


BASE_MUTATORS: List[Tuple[str, Callable[[List[dict], random.Random], Optional[str]]]] = [
    ("univ_algebra", mut_universe_algebra),
    ("ind_recursor", mut_inductive_recursor),
    ("red_defeq", mut_reduction_defeq),
    ("repr_shortcuts", mut_representation_shortcuts),
    ("ind_dup_lparam", mut_ind_dup_level_param),
    ("ind_forged_rhs", mut_ind_forged_rec_rhs_const),
    ("red_proj_target", mut_red_proj_corrupt_target),
    ("red_dead_bad_let", mut_red_dead_ill_typed_let),
]


def mut_combo_chain_2_3(objs: List[dict], rng: random.Random) -> Optional[str]:
    """Apply 2-3 distinct mutators sequentially to test interacting kernel paths."""
    k = rng.choice([2, 3])
    chosen = rng.sample(BASE_MUTATORS, k)
    tags = []
    for _, fn in chosen:
        tag = fn(objs, rng)
        if tag:
            tags.append(tag)
    if not tags:
        return None
    return "combo:" + "+".join(tags)


def _emi_alpha_rename(objs: List[dict], rng: random.Random) -> Optional[str]:
    binders = [
        i
        for i, o in enumerate(objs)
        if "ie" in o and any(k in o for k in ("lam", "forallE", "letE"))
    ]
    if not binders:
        return None
    mutated = False
    for idx in rng.sample(binders, min(3, len(binders))):
        earlier_names = [
            o["in"] for o in objs[:idx] if "in" in o and isinstance(o["in"], int)
        ]
        if not earlier_names:
            continue
        o = objs[idx]
        for k in ("lam", "forallE", "letE"):
            if k in o:
                o[k]["name"] = rng.choice(earlier_names)
                mutated = True
    return "emi:alpha_rename" if mutated else None


def mut_emi_meaning_preserving(objs: List[dict], rng: random.Random) -> Optional[str]:
    """Meaning-preserving EMI perturbation on valid exports: alpha-rename, reorder, or monotonic mdata wrap."""
    r = rng.random()
    if r < 0.50:
        return _emi_alpha_rename(objs, rng)
    if r < 0.85:
        # reorder_independent: swap last two declarations if both are thm/axiom and independent
        decl_idxs = [i for i, o in enumerate(objs) if _is_decl(o)]
        if len(decl_idxs) >= 2:
            i1, i2 = decl_idxs[-2], decl_idxs[-1]
            if i2 == i1 + 1:
                o1, o2 = objs[i1], objs[i2]
                if ("thm" in o1 or "axiom" in o1) and ("thm" in o2 or "axiom" in o2):
                    n1 = (o1.get("thm") or o1.get("axiom"))["name"]
                    if n1 != (o2.get("thm") or o2.get("axiom"))["name"]:
                        const_names = {
                            o["const"]["name"]
                            for o in objs
                            if "ie" in o and "const" in o and "name" in o["const"]
                        }
                        if n1 not in const_names:
                            objs[i1], objs[i2] = objs[i2], objs[i1]
                            return "emi:reorder_decls"
        return _emi_alpha_rename(objs, rng)
    # Strictly monotonic mdata_wrap: only wrap def/thm appearing AFTER the last ie record
    last_ie_idx = max((i for i, o in enumerate(objs) if "ie" in o), default=-1)
    decl_idxs = [
        i for i, o in enumerate(objs) if i > last_ie_idx and any(k in o for k in ("def", "thm"))
    ]
    if not decl_idxs:
        return _emi_alpha_rename(objs, rng)
    di = rng.choice(decl_idxs)
    k = "def" if "def" in objs[di] else "thm"
    old_val = objs[di][k]["value"]
    new_ie = _next_id(objs, "ie")
    objs.insert(di, {"ie": new_ie, "mdata": {"data": {"emi": 1}, "expr": old_val}})
    objs[di + 1][k]["value"] = new_ie
    return "emi:mdata_wrap"


ALL_ARMS: List[Tuple[str, Callable[[List[dict], random.Random], Optional[str]]]] = (
    BASE_MUTATORS
    + [
        ("combo_2_3", mut_combo_chain_2_3),
        ("emi_preserve", mut_emi_meaning_preserving),
    ]
)


# ---------------------------------------------------------------------------
# Streaming Real-World Corpus Prefix Slicer
# ---------------------------------------------------------------------------


def extract_corpus_prefix_slice(
    corpus_path: pathlib.Path,
    target_decls: int,
    max_lines: int = 150_000,
) -> Optional[str]:
    """Stream a large NDJSON corpus line-by-line, stop after `target_decls` decls, and GC unused records."""
    records: List[Tuple[str, dict]] = []
    decl_count = 0
    try:
        with open(corpus_path, "r", encoding="utf-8", errors="replace") as fp:
            for line_no, raw in enumerate(fp):
                if line_no >= max_lines:
                    break
                s = raw.strip()
                if not s:
                    continue
                try:
                    obj = json.loads(s)
                except json.JSONDecodeError:
                    continue
                records.append((s, obj))
                if _is_decl(obj):
                    decl_count += 1
                    if decl_count >= target_decls:
                        break
    except OSError:
        return None
    if decl_count < 3:
        return None
    gced = gc_unused_records(records)
    return "\n".join(r for r, _ in gced) + "\n"


# ---------------------------------------------------------------------------
# Core Engine
# ---------------------------------------------------------------------------


class ContinuousHillClimb:
    def __init__(self, args: argparse.Namespace) -> None:
        self.args = args
        self.out_dir = pathlib.Path(args.out_dir).resolve()
        self.repros_dir = self.out_dir / "repros"
        self.scratch_dir = self.out_dir / "scratch"
        self.status_path = self.out_dir / "status.json"
        self.findings_path = self.out_dir / "findings.jsonl"
        self.stop_file = self.out_dir / "STOP"

        self.out_dir.mkdir(parents=True, exist_ok=True)
        self.repros_dir.mkdir(parents=True, exist_ok=True)
        self.scratch_dir.mkdir(parents=True, exist_ok=True)
        # Keep child temp files (like nanoda config JSON) inside scratch_dir
        os.environ["TMPDIR"] = str(self.scratch_dir)
        tempfile.tempdir = str(self.scratch_dir)

        self.primaries: Set[str] = set(args.primary or [])
        self.oracles: List[OracleSpec] = self._build_oracles()
        self.oracle_map: Dict[str, OracleSpec] = {o.name: o for o in self.oracles}

        self.rng = random.Random(args.seed if args.seed is not None else int(time.time()))
        self.stop_event = threading.Event()
        self.lock = threading.Lock()

        self.started_at = time.time()
        self.last_status_ts = 0.0
        self.stage = "init"
        self.total_evals = 0
        self.wave1_done = 0
        self.wave1_total = 0
        self.hillclimb_iters = 0
        self.corpus_slices = 0

        # Per-checker telemetry
        self.per_checker: Dict[str, Dict[str, int]] = {
            o.name: {
                "accept": 0,
                "reject": 0,
                "decline": 0,
                "crash": 0,
                "timeout": 0,
                "soundness_kills": 0,
                "completeness_splits": 0,
                "metamorphic_bugs": 0,
            }
            for o in self.oracles
        }

        # UCB1 bandit state
        self.arm_pulls: Dict[str, int] = {name: 0 for name, _ in ALL_ARMS}
        self.arm_rewards: Dict[str, float] = {name: 0.0 for name, _ in ALL_ARMS}
        self.arm_hits: Dict[str, int] = {name: 0 for name, _ in ALL_ARMS}

        # Bounded in-memory seed pools
        self.valid_seeds: List[Tuple[str, str, Set[str]]] = []  # (label, ndjson_text, accepting_checkers)
        self.edge_seeds: List[Tuple[str, str]] = []
        self.frontier: Deque[Tuple[str, str]] = collections.deque(maxlen=64)

        # Deduplicated findings tracking
        self.seen_findings: Dict[str, int] = {}
        self.non_primary_shrunk_count = 0
        self.primary_alerts = 0
        self.recent_findings: Deque[dict] = collections.deque(maxlen=8)
        self._load_existing_findings()

    def _build_oracles(self) -> List[OracleSpec]:
        oracles: List[OracleSpec] = []
        seen_names: Set[str] = set()
        for spec in self.args.checker or []:
            if "=" not in spec:
                raise ValueError(f"Invalid --checker '{spec}'; expected NAME=CMD")
            name, cmd_str = spec.split("=", 1)
            name = name.strip()
            if name in seen_names:
                continue
            seen_names.add(name)
            oracles.append(OracleSpec(name, "cli", shlex.split(cmd_str), verified=False))
        if self.args.include_bundled_oracles:
            for o in discover_oracles():
                if o.name not in seen_names:
                    seen_names.add(o.name)
                    oracles.append(o)
        if not oracles:
            raise ValueError("No checkers configured! Pass --checker NAME=CMD and/or --include-bundled-oracles.")
        return oracles

    def _load_existing_findings(self) -> None:
        if not self.findings_path.exists():
            return
        try:
            with open(self.findings_path, "r", encoding="utf-8") as fp:
                for line in fp:
                    s = line.strip()
                    if not s:
                        continue
                    try:
                        rec = json.loads(s)
                    except json.JSONDecodeError:
                        continue
                    fkey = rec.get("dedup_key")
                    if fkey:
                        self.seen_findings[fkey] = self.seen_findings.get(fkey, 0) + 1
                    if rec.get("is_primary"):
                        self.primary_alerts += 1
                    elif rec.get("repro_path"):
                        self.non_primary_shrunk_count += 1
                    self.recent_findings.append(
                        {
                            "kind": rec.get("kind"),
                            "checker": rec.get("checker"),
                            "source": rec.get("source"),
                            "repro": rec.get("repro_path"),
                            "primary": rec.get("is_primary"),
                        }
                    )
        except OSError:
            pass

    def should_stop(self) -> bool:
        if self.stop_event.is_set():
            return True
        if self.stop_file.exists():
            return True
        if self.args.duration_s > 0 and (time.time() - self.started_at) >= self.args.duration_s:
            return True
        return False

    def _janitor(self, force_all: bool = False) -> None:
        now = time.time()
        try:
            for entry in self.scratch_dir.iterdir():
                try:
                    if force_all or (now - entry.stat().st_mtime) > 60.0:
                        if entry.is_dir():
                            shutil.rmtree(entry, ignore_errors=True)
                        else:
                            entry.unlink(missing_ok=True)
                except OSError:
                    pass
        except OSError:
            pass

    def _dir_size_mb(self, path: pathlib.Path) -> float:
        total = 0
        try:
            for root, _, files in os.walk(path):
                for fn in files:
                    try:
                        total += os.path.getsize(os.path.join(root, fn))
                    except OSError:
                        pass
        except OSError:
            pass
        return total / (1024.0 * 1024.0)

    def _repro_count(self) -> int:
        try:
            return sum(1 for p in self.repros_dir.glob("*.ndjson"))
        except OSError:
            return 0

    def _eval_text(self, ndjson_text: str) -> Dict[str, RunResult]:
        """Write text to a temp file in scratch_dir, run all checkers, unlink in finally."""
        with tempfile.NamedTemporaryFile(
            "w", suffix=".ndjson", delete=False, encoding="utf-8", dir=str(self.scratch_dir)
        ) as tf:
            tf.write(ndjson_text)
            tmp_path = pathlib.Path(tf.name)
        try:
            return self._eval_path(tmp_path)
        finally:
            try:
                tmp_path.unlink(missing_ok=True)
            except OSError:
                pass

    def _eval_path(self, ndjson_path: pathlib.Path) -> Dict[str, RunResult]:
        results: Dict[str, RunResult] = {}
        for o in self.oracles:
            results[o.name] = run_oracle(o, ndjson_path, timeout_s=self.args.timeout_s)
        with self.lock:
            self.total_evals += 1
            for name, res in results.items():
                st = self.per_checker[name]
                if res.verdict in st:
                    st[res.verdict] += 1
            if self.total_evals % 100 == 0:
                self._janitor(force_all=False)
        return results

    def _classify_results(
        self,
        results: Dict[str, RunResult],
        *,
        is_emi: bool = False,
        baseline_accepts: Optional[Set[str]] = None,
    ) -> List[Tuple[str, str]]:
        """Return list of (finding_kind, offending_checker_name)."""
        findings: List[Tuple[str, str]] = []
        verified_rejects = [
            n for n, r in results.items() if self.oracle_map[n].verified and r.verdict == "reject"
        ]
        all_rejects = [n for n, r in results.items() if r.verdict == "reject"]
        all_accepts = [n for n, r in results.items() if r.verdict == "accept"]

        for name, res in results.items():
            if res.verdict in ("crash", "timeout"):
                findings.append(("CRASH_OR_TIMEOUT", name))
            elif res.verdict == "accept":
                other_rejects = [r for r in all_rejects if r != name]
                if len(verified_rejects) >= 1 or len(other_rejects) >= 2:
                    findings.append(("SOUNDNESS_KILL", name))
            elif res.verdict == "reject":
                other_accepts = [a for a in all_accepts if a != name]
                if len(other_accepts) >= 2:
                    findings.append(("COMPLETENESS_SPLIT", name))

            if is_emi and baseline_accepts and name in baseline_accepts:
                if res.verdict in ("reject", "crash", "timeout"):
                    findings.append(("METAMORPHIC_BUG", name))
        return findings

    def _record_finding(
        self,
        kind: str,
        checker: str,
        source: str,
        ndjson_text: str,
        results: Dict[str, RunResult],
    ) -> Tuple[bool, float]:
        """Deduplicate, optionally shrink & persist finding. Returns (is_new, reward)."""
        verdict_sig = ",".join(f"{k}={results[k].verdict}" for k in sorted(results))
        raw_hash = hashlib.sha256(ndjson_text.encode("utf-8")).hexdigest()[:12]
        is_primary = checker in self.primaries

        # Keep signal razor-sharp: log/reward SOUNDNESS_KILL on any checker,
        # and CRASH/EMI/COMPLETENESS only on --primary checkers.
        if not is_primary and kind != "SOUNDNESS_KILL":
            return False, 0.0

        # Preliminary dedup check before spending shrink budget
        prelim_key = f"{kind}|{checker}|{verdict_sig}|{raw_hash}"
        with self.lock:
            if prelim_key in self.seen_findings:
                self.seen_findings[prelim_key] += 1
                return False, 0.0

        repro_rel: Optional[str] = None
        final_hash = raw_hash
        shrink_stats: Optional[dict] = None

        should_shrink = False
        with self.lock:
            under_caps = (
                self._dir_size_mb(self.repros_dir) < self.args.max_findings_mb
                and self._repro_count() < self.args.max_repros
            )
            if under_caps:
                if is_primary and kind in ("SOUNDNESS_KILL", "CRASH_OR_TIMEOUT", "METAMORPHIC_BUG"):
                    should_shrink = True
                elif (
                    not is_primary
                    and kind == "SOUNDNESS_KILL"
                    and self.non_primary_shrunk_count < 20
                ):
                    should_shrink = True

        if should_shrink:
            target_oracle = self.oracle_map[checker]
            expected_verdict = results[checker].verdict
            # For SOUNDNESS_KILL, preserve target=accept AND at least one rejecting oracle still rejects
            rejecting_oracles = [
                self.oracle_map[n]
                for n, r in results.items()
                if n != checker and r.verdict == "reject"
            ]
            # Prefer verified oracle for fast shrink predicate
            rejecting_oracles.sort(key=lambda o: (not o.verified, o.name))
            ref_oracles = rejecting_oracles[:2]

            def _pred(p: pathlib.Path) -> bool:
                tr = run_oracle(target_oracle, p, timeout_s=self.args.timeout_s)
                if tr.verdict != expected_verdict:
                    return False
                if kind == "SOUNDNESS_KILL" and ref_oracles:
                    return any(
                        run_oracle(ro, p, timeout_s=self.args.timeout_s).verdict == "reject"
                        for ro in ref_oracles
                    )
                return True

            try:
                shrunk_text, shrink_stats = shrink_ndjson(
                    ndjson_text, _pred, max_checks=50, scratch_dir=self.scratch_dir
                )
            except Exception:
                shrunk_text = ndjson_text
                shrink_stats = {"error": "shrink_failed"}

            final_hash = hashlib.sha256(shrunk_text.encode("utf-8")).hexdigest()[:12]
            dedup_key = f"{kind}|{checker}|{verdict_sig}|{final_hash}"
            with self.lock:
                if dedup_key in self.seen_findings:
                    self.seen_findings[dedup_key] += 1
                    self.seen_findings[prelim_key] = 1
                    return False, 0.0
                tag = f"{kind.lower()}_{checker}"
                meta = {
                    "kind": kind,
                    "checker": checker,
                    "is_primary": is_primary,
                    "source": source,
                    "verdicts": {k: {"verdict": v.verdict, "rc": v.exit_code} for k, v in results.items()},
                    "shrink": shrink_stats,
                    "timestamp": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
                }
                saved = save_regression(self.repros_dir, tag, shrunk_text, meta)
                repro_rel = str(saved.relative_to(self.out_dir))
                if not is_primary:
                    self.non_primary_shrunk_count += 1
        else:
            dedup_key = prelim_key

        with self.lock:
            if dedup_key in self.seen_findings:
                self.seen_findings[dedup_key] += 1
                return False, 0.0
            self.seen_findings[dedup_key] = 1
            self.seen_findings[prelim_key] = 1
            st = self.per_checker[checker]
            if kind == "SOUNDNESS_KILL":
                st["soundness_kills"] += 1
            elif kind == "COMPLETENESS_SPLIT":
                st["completeness_splits"] += 1
            elif kind == "METAMORPHIC_BUG":
                st["metamorphic_bugs"] += 1
            if is_primary and kind in ("SOUNDNESS_KILL", "CRASH_OR_TIMEOUT", "METAMORPHIC_BUG"):
                self.primary_alerts += 1

            record = {
                "ts": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
                "dedup_key": dedup_key,
                "kind": kind,
                "checker": checker,
                "is_primary": is_primary,
                "source": source,
                "verdicts": {k: v.verdict for k, v in results.items()},
                "rc": {k: v.exit_code for k, v in results.items()},
                "repro_path": repro_rel,
                "shrink": shrink_stats,
            }
            try:
                with open(self.findings_path, "a", encoding="utf-8") as fp:
                    fp.write(json.dumps(record, separators=(",", ":")) + "\n")
            except OSError:
                pass
            self.recent_findings.append(
                {
                    "kind": kind,
                    "checker": checker,
                    "source": source,
                    "repro": repro_rel,
                    "primary": is_primary,
                }
            )

        # Compute bandit reward
        if is_primary:
            if kind == "SOUNDNESS_KILL":
                return True, 10.0
            if kind == "CRASH_OR_TIMEOUT":
                return True, 6.0
            if kind == "METAMORPHIC_BUG":
                return True, 4.0
            return True, 1.0
        else:
            if kind == "SOUNDNESS_KILL":
                return True, 2.0
            return True, 1.0

    def _write_status(self, force: bool = False) -> None:
        now = time.time()
        if not force and (now - self.last_status_ts) < self.args.status_interval_s:
            return
        self.last_status_ts = now
        uptime = max(0.001, now - self.started_at)
        disk_free_gb = shutil.disk_usage(self.out_dir).free / (1024.0 ** 3)
        out_mb = self._dir_size_mb(self.out_dir)

        with self.lock:
            top_muts = sorted(
                [
                    {
                        "arm": a,
                        "pulls": self.arm_pulls[a],
                        "hits": self.arm_hits[a],
                        "avg_reward": round(self.arm_rewards[a] / max(1, self.arm_pulls[a]), 3),
                    }
                    for a in self.arm_pulls
                ],
                key=lambda x: (-x["avg_reward"], -x["hits"]),
            )[:6]
            payload = {
                "pid": os.getpid(),
                "started_at": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime(self.started_at)),
                "updated_at": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime(now)),
                "uptime_s": round(uptime, 1),
                "stage": self.stage,
                "total_evals": self.total_evals,
                "evals_per_min": round(self.total_evals / (uptime / 60.0), 1),
                "wave1_progress": f"{self.wave1_done}/{self.wave1_total}",
                "hillclimb_iters": self.hillclimb_iters,
                "corpus_slices": self.corpus_slices,
                "seed_pool": {
                    "valid": len(self.valid_seeds),
                    "edge": len(self.edge_seeds),
                    "frontier": len(self.frontier),
                },
                "unique_findings_total": len(self.seen_findings),
                "primary_alerts": self.primary_alerts,
                "repros_saved": self._repro_count(),
                "per_checker_stats": copy.deepcopy(self.per_checker),
                "primaries": sorted(self.primaries),
                "top_mutators": top_muts,
                "out_dir_mb": round(out_mb, 2),
                "vm_free_gb": round(disk_free_gb, 2),
                "recent_findings": list(self.recent_findings)[-5:],
            }
        tmp = self.out_dir / ".status.json.tmp"
        try:
            tmp.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
            os.replace(tmp, self.status_path)
        except OSError:
            pass

    # -----------------------------------------------------------------------
    # Wave 1: Cross-Corpus Differential Sweep
    # -----------------------------------------------------------------------

    def _discover_seeds(self) -> List[pathlib.Path]:
        max_bytes = int(self.args.max_seed_kb * 1024)
        seen_hashes: Set[str] = set()
        seeds: List[pathlib.Path] = []
        for sdir in self.args.seed_dir or []:
            root = pathlib.Path(sdir)
            if not root.exists():
                continue
            for p in sorted(root.rglob("*.ndjson")):
                try:
                    sz = p.stat().st_size
                    if sz == 0 or sz > max_bytes:
                        continue
                    data = p.read_bytes()
                except OSError:
                    continue
                h = hashlib.sha256(data).hexdigest()
                if h in seen_hashes:
                    continue
                seen_hashes.add(h)
                seeds.append(p)
                if self.args.max_seeds > 0 and len(seeds) >= self.args.max_seeds:
                    return seeds
        return seeds

    def _process_wave1_seed(self, path: pathlib.Path) -> None:
        if self.should_stop():
            return
        try:
            text = path.read_text(encoding="utf-8", errors="replace")
        except OSError:
            return
        results = self._eval_path(path)
        findings = self._classify_results(results)
        label = f"seed:{path.parent.name}/{path.name}"
        for kind, checker in findings:
            self._record_finding(kind, checker, label, text, results)

        # Populate bounded seed pools (<= 256 KB, max 128 valid + 128 edge)
        if len(text) <= 256 * 1024:
            accepting = {k for k, r in results.items() if r.verdict == "accept"}
            rejects = sum(1 for r in results.values() if r.verdict == "reject")
            with self.lock:
                if len(accepting) >= 2 and rejects == 0:
                    if len(self.valid_seeds) < 128:
                        self.valid_seeds.append((label, text, accepting))
                else:
                    if len(self.edge_seeds) < 128:
                        self.edge_seeds.append((label, text))

        with self.lock:
            self.wave1_done += 1
        self._write_status()

    def run_wave1(self) -> None:
        self.stage = "wave1_sweep"
        seeds = self._discover_seeds()
        self.wave1_total = len(seeds)
        self._write_status(force=True)
        if not seeds:
            return
        with concurrent.futures.ThreadPoolExecutor(max_workers=self.args.workers) as pool:
            futs = [pool.submit(self._process_wave1_seed, p) for p in seeds]
            for f in concurrent.futures.as_completed(futs):
                if self.should_stop():
                    break
                try:
                    f.result()
                except Exception:
                    pass
        self._write_status(force=True)

    # -----------------------------------------------------------------------
    # Wave 2 & 3: Adaptive UCB1 Hill-Climb + Periodic Corpus Prefix Slicing
    # -----------------------------------------------------------------------

    def _select_arm(self) -> Tuple[str, Callable[[List[dict], random.Random], Optional[str]]]:
        with self.lock:
            # Ensure every arm gets pulled at least once
            for name, fn in ALL_ARMS:
                if self.arm_pulls[name] == 0:
                    return name, fn
            if self.rng.random() < 0.25:
                return self.rng.choice(ALL_ARMS)
            total_pulls = sum(self.arm_pulls.values())
            best_arm = ALL_ARMS[0]
            best_score = -1.0
            for name, fn in ALL_ARMS:
                n = self.arm_pulls[name]
                avg = self.arm_rewards[name] / n
                ucb = avg + 1.414 * math.sqrt(math.log(max(2, total_pulls)) / n)
                if ucb > best_score:
                    best_score = ucb
                    best_arm = (name, fn)
            return best_arm

    def _pick_seed(self, prefer_valid: bool) -> Optional[Tuple[str, str, Optional[Set[str]]]]:
        with self.lock:
            if prefer_valid and self.valid_seeds:
                return self.rng.choice(self.valid_seeds)
            if self.frontier and self.rng.random() < 0.35:
                lbl, txt = self.rng.choice(list(self.frontier))
                return (lbl, txt, None)
            choices: List[Tuple[str, str, Optional[Set[str]]]] = []
            if self.valid_seeds:
                choices.append(self.rng.choice(self.valid_seeds))
            if self.edge_seeds:
                lbl, txt = self.rng.choice(self.edge_seeds)
                choices.append((lbl, txt, None))
            if not choices:
                return None
            return self.rng.choice(choices)

    def _run_one_mutation(
        self,
        forced_seed: Optional[Tuple[str, str]] = None,
        forced_baseline: Optional[Set[str]] = None,
    ) -> None:
        if self.should_stop():
            return
        arm_name, arm_fn = self._select_arm()
        is_emi = arm_name == "emi_preserve"
        if forced_seed is not None:
            seed_label, seed_text = forced_seed
            baseline_accepts = forced_baseline
        else:
            picked = self._pick_seed(prefer_valid=is_emi)
            if picked is None:
                return
            seed_label, seed_text, baseline_accepts = picked
        try:
            objs = _parse_lines(seed_text)
        except Exception:
            return
        if not objs:
            return

        if is_emi and baseline_accepts is None:
            # Skip EMI on non-valid seeds where baseline acceptance wasn't recorded
            with self.lock:
                self.arm_pulls[arm_name] += 1
            return

        mut_objs = copy.deepcopy(objs)
        mut_tag = arm_fn(mut_objs, self.rng)
        if not mut_tag:
            with self.lock:
                self.arm_pulls[arm_name] += 1
            return
        mut_text = _dump_lines(mut_objs)
        results = self._eval_text(mut_text)
        findings = self._classify_results(
            results, is_emi=is_emi, baseline_accepts=baseline_accepts
        )

        total_reward = 0.0
        any_new = False
        src = f"{arm_name}({mut_tag})@{seed_label}"
        for kind, checker in findings:
            is_new, rew = self._record_finding(kind, checker, src, mut_text, results)
            if is_new:
                any_new = True
                total_reward += rew

        # Promote interesting mutated seeds into bounded frontier
        if any_new and len(mut_text) <= 256 * 1024:
            with self.lock:
                self.frontier.append((f"frontier:{mut_tag}", mut_text))

        with self.lock:
            self.arm_pulls[arm_name] += 1
            self.arm_rewards[arm_name] += total_reward
            if any_new:
                self.arm_hits[arm_name] += 1
            self.hillclimb_iters += 1
        self._write_status()

    def _run_corpus_slice_harvest(self) -> None:
        corpora = [pathlib.Path(c) for c in (self.args.corpus or []) if pathlib.Path(c).exists()]
        if not corpora or self.should_stop():
            return
        prev_stage = self.stage
        self.stage = "wave3_corpus_slice"
        self._write_status()
        cpath = self.rng.choice(corpora)
        k_decls = self.rng.randint(50, 200)
        slice_text = extract_corpus_prefix_slice(cpath, target_decls=k_decls, max_lines=150_000)
        if slice_text:
            label = f"corpus:{cpath.name[:24]}#d{k_decls}"
            results = self._eval_text(slice_text)
            findings = self._classify_results(results)
            for kind, checker in findings:
                self._record_finding(kind, checker, label, slice_text, results)
            with self.lock:
                self.corpus_slices += 1
            slice_accepts = {k for k, r in results.items() if r.verdict == "accept"}
            # Run 8 mutations on this fresh real-world slice
            for _ in range(8):
                if self.should_stop():
                    break
                self._run_one_mutation(forced_seed=(label, slice_text), forced_baseline=slice_accepts)
        self.stage = prev_stage
        self._write_status()

    def run_wave2_and_3(self) -> None:
        self.stage = "wave2_hillclimb"
        self._write_status(force=True)
        # If no seeds were found, harvest a corpus slice first
        if not self.valid_seeds and not self.edge_seeds and self.args.corpus:
            self._run_corpus_slice_harvest()

        with concurrent.futures.ThreadPoolExecutor(max_workers=self.args.workers) as pool:
            pending: Set[concurrent.futures.Future] = set()
            next_corpus_at = 80
            while not self.should_stop():
                # Periodically run Wave 3 corpus harvest
                if self.args.corpus and self.hillclimb_iters >= next_corpus_at:
                    next_corpus_at = self.hillclimb_iters + 80
                    self._run_corpus_slice_harvest()
                    continue

                while len(pending) < self.args.workers and not self.should_stop():
                    pending.add(pool.submit(self._run_one_mutation))
                if not pending:
                    break
                done, pending = concurrent.futures.wait(
                    pending, timeout=0.5, return_when=concurrent.futures.FIRST_COMPLETED
                )
                for f in done:
                    try:
                        f.result()
                    except Exception:
                        pass

    def run(self) -> int:
        def _handle_sig(_signum, _frame):
            self.stop_event.set()

        signal.signal(signal.SIGINT, _handle_sig)
        signal.signal(signal.SIGTERM, _handle_sig)
        try:
            self.run_wave1()
            if not self.should_stop():
                self.run_wave2_and_3()
        finally:
            self.stage = "stopped"
            self._janitor(force_all=True)
            self._write_status(force=True)
        return 0


def parse_args() -> argparse.Namespace:
    ap = argparse.ArgumentParser(description="Continuous self-cleaning N-way Lean 4 differential verifier")
    ap.add_argument("--checker", action="append", default=[], help="Checker spec NAME=CMD (repeatable)")
    ap.add_argument("--include-bundled-oracles", action="store_true", help="Include con-leche, con-ron, nanoda_bin")
    ap.add_argument("--primary", action="append", default=[], help="Primary checker name for auto-shrink/alerts")
    ap.add_argument("--seed-dir", action="append", default=[], help="Directory of .ndjson seed files (repeatable)")
    ap.add_argument("--corpus", action="append", default=[], help="Large .ndjson corpus for prefix slicing (repeatable)")
    ap.add_argument("--out-dir", required=True, help="Output directory for status.json, findings.jsonl, repros/, scratch/")
    ap.add_argument("--workers", type=int, default=2, help="Concurrent evaluation workers (default: 2)")
    ap.add_argument("--timeout-s", type=float, default=8.0, help="Per-checker timeout in seconds (default: 8.0)")
    ap.add_argument("--duration-s", type=float, default=0.0, help="Max runtime in seconds (0 = indefinite)")
    ap.add_argument("--status-interval-s", type=float, default=30.0, help="Status heartbeat interval in seconds")
    ap.add_argument("--max-findings-mb", type=float, default=50.0, help="Max disk budget for repros/ in MB")
    ap.add_argument("--max-repros", type=int, default=150, help="Max saved repro .ndjson files")
    ap.add_argument("--max-seeds", type=int, default=0, help="Max Wave-1 seeds (0 = unlimited)")
    ap.add_argument("--max-seed-kb", type=int, default=512, help="Max seed file size in KB (default: 512)")
    ap.add_argument("--seed", type=int, default=None, help="Optional PRNG seed")
    return ap.parse_args()


def main() -> int:
    args = parse_args()
    engine = ContinuousHillClimb(args)
    return engine.run()


if __name__ == "__main__":
    raise SystemExit(main())
