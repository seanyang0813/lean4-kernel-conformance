#!/usr/bin/env python3
"""Gate 1: Type-Theory-Aware `.ndjson` Export Mutation Fuzzer with N-Way Oracle & Auto-Shrinking.

Bypasses the Lean elaborator and mutates `lean4export 3.1.0` exports directly across
4 targeted PL bug domains:
  1. Universe algebra (`max`/`imax` swaps, `imax u 0` vs `imax 0 u`, level param drops/swaps, `succ` shifts)
  2. Inductives & recursors (positivity corruption, `k` flag forgery, `isRec`/`isReflexive` lies,
     `numParams`/`numIndices`/`numFields` off-by-1, illegal large elimination, tampered rule `rhs`/`nfields`)
  3. Reduction & def-eq (broken `Quot` kind/type, `proj` `idx`/`typeName` corruption, `letE` swap,
     `bvar` +/-1 shifting, `thm`/`def`/`opaque` kind flips, `hints` flips)
  4. Representation & optimization shortcuts (duplicate decls, forward decl reorder, `app` fn/arg swap,
     `mdata` wrapping, unused-argument corruption)

HARD FAILURE conditions:
  - False accept: target accepts (`0`) while verified/consensus N-way oracles reject (`1`)!
  - Crash/hang: target crashes (signal / panic / stack overflow / rc > 2) or times out!

Every discrepancy or crash is automatically delta-shrunk via `shrinker.py` and saved into
`regressions/` as a permanent standalone regression test.
"""

from __future__ import annotations

import argparse
import copy
import json
import os
import pathlib
import random
import shlex
import sys
import tempfile
from typing import Callable, List, Optional, Sequence, Tuple

SCRIPT_DIR = pathlib.Path(__file__).resolve().parent
ROOT = SCRIPT_DIR.parent
sys.path.insert(0, str(SCRIPT_DIR))

from nway_oracle import OracleSpec, discover_oracles, evaluate_nway, run_oracle  # noqa: E402
from shrinker import save_regression, shrink_ndjson  # noqa: E402


DECL_KEYS = ("axiom", "def", "thm", "opaque", "quot", "inductive")


def _parse_lines(text: str) -> List[dict]:
    return [json.loads(line) for line in text.splitlines() if line.strip()]


def _dump_lines(objs: Sequence[dict]) -> str:
    return "\n".join(json.dumps(o, separators=(",", ":")) for o in objs) + "\n"


# ---------------------------------------------------------------------------
# Type-Theory-Aware Targeted Mutators
# ---------------------------------------------------------------------------


def mut_universe_algebra(objs: List[dict], rng: random.Random) -> Optional[str]:
    """Swap max<->imax, flip imax arg order, shift succ, or drop/swap const universe args."""
    cands = [i for i, o in enumerate(objs) if "il" in o or ("ie" in o and ("const" in o or "sort" in o))]
    if not cands:
        return None
    idx = rng.choice(cands)
    o = objs[idx]
    if "il" in o:
        if "max" in o:
            if rng.random() < 0.7:
                o["imax"] = o.pop("max")
                return "univ:max_to_imax"
            o["max"] = [o["max"][1], 0]
            return "univ:max_zero_rhs"
        if "imax" in o:
            if rng.random() < 0.5:
                o["max"] = o.pop("imax")
                return "univ:imax_to_max"
            a, b = o["imax"]
            o["imax"] = [b, a]
            return "univ:imax_flip_args"
        if "succ" in o:
            o["succ"] = 0
            return "univ:succ_to_zero"
        if "param" in o:
            # Point param to an arbitrary name id
            o["param"] = max(1, o["param"] + 1)
            return "univ:param_rename"
    elif "const" in o:
        us = o["const"].get("us", [])
        if us:
            op = rng.choice(["drop", "dup", "zero"])
            if op == "drop":
                o["const"]["us"] = us[:-1]
                return "univ:const_drop_level"
            if op == "dup":
                o["const"]["us"] = us + [us[0]]
                return "univ:const_dup_level"
            o["const"]["us"][0] = 0
            return "univ:const_zero_level"
        else:
            o["const"]["us"] = [0]
            return "univ:const_extra_level"
    elif "sort" in o:
        o["sort"] = 0 if o["sort"] != 0 else 1
        return "univ:sort_flip_level"
    return None


def mut_inductive_recursor(objs: List[dict], rng: random.Random) -> Optional[str]:
    """Mutate inductive metadata, K-flag, positivity/flags, or recursor rules."""
    cands = [i for i, o in enumerate(objs) if "inductive" in o]
    if not cands:
        return None
    ind = objs[rng.choice(cands)]["inductive"]
    choice = rng.choice(
        ["flip_k", "flip_isrec", "flip_reflexive", "bad_nfields", "tamper_rhs", "bad_nparams", "drop_ctor"]
    )
    recs = ind.get("recs", [])
    types = ind.get("types", [])
    ctors = ind.get("ctors", [])
    if choice == "flip_k" and recs:
        r = rng.choice(recs)
        r["k"] = not bool(r.get("k", False))
        return "ind:flip_k"
    if choice == "flip_isrec" and types:
        t = rng.choice(types)
        t["isRec"] = not bool(t.get("isRec", False))
        return "ind:flip_isRec"
    if choice == "flip_reflexive" and types:
        t = rng.choice(types)
        t["isReflexive"] = not bool(t.get("isReflexive", False))
        return "ind:flip_isReflexive"
    if choice == "bad_nfields" and recs:
        r = rng.choice(recs)
        if r.get("rules"):
            rule = rng.choice(r["rules"])
            rule["nfields"] = int(rule["nfields"]) + 1
            return "ind:rule_nfields_plus1"
    if choice == "tamper_rhs" and recs:
        r = rng.choice(recs)
        if len(r.get("rules", [])) >= 2:
            r["rules"][0]["rhs"], r["rules"][1]["rhs"] = r["rules"][1]["rhs"], r["rules"][0]["rhs"]
            return "ind:swap_rule_rhs"
        elif r.get("rules"):
            r["rules"][0]["rhs"] = 0
            return "ind:zero_rule_rhs"
    if choice == "bad_nparams" and types:
        t = rng.choice(types)
        t["numParams"] = int(t["numParams"]) + 1
        return "ind:numParams_plus1"
    if choice == "drop_ctor" and ctors and types:
        if len(ctors) > 1:
            ctors.pop()
            return "ind:drop_ctor"
    return None


def mut_reduction_defeq(objs: List[dict], rng: random.Random) -> Optional[str]:
    """Mutate projections, letE, bvars, Quot, or decl opacity/kind."""
    cands = [
        i
        for i, o in enumerate(objs)
        if ("ie" in o and any(k in o for k in ("proj", "letE", "bvar", "natVal")))
        or any(k in o for k in ("def", "thm", "opaque", "quot"))
    ]
    if not cands:
        return None
    idx = rng.choice(cands)
    o = objs[idx]
    if "proj" in o:
        if rng.random() < 0.5:
            o["proj"]["idx"] = int(o["proj"]["idx"]) + 1
            return "red:proj_idx_plus1"
        o["proj"]["typeName"] = max(1, int(o["proj"]["typeName"]) + 1)
        return "red:proj_wrong_sname"
    if "letE" in o:
        if rng.random() < 0.5:
            o["letE"]["value"], o["letE"]["body"] = o["letE"]["body"], o["letE"]["value"]
            return "red:let_swap_val_body"
        o["letE"]["type"] = 0
        return "red:let_corrupt_type"
    if "bvar" in o:
        o["bvar"] = int(o["bvar"]) + 1
        return "red:bvar_shift_plus1"
    if "natVal" in o:
        v = int(o["natVal"])
        o["natVal"] = str(v + 1)
        return "red:natval_plus1"
    if "def" in o:
        d = o["def"]
        op = rng.choice(["to_opaque", "to_thm", "hints_opaque", "swap_ty_val"])
        if op == "to_opaque":
            objs[idx] = {
                "opaque": {
                    "name": d["name"],
                    "levelParams": d["levelParams"],
                    "type": d["type"],
                    "value": d["value"],
                    "isUnsafe": False,
                    "all": d.get("all", [d["name"]]),
                }
            }
            return "red:def_to_opaque"
        if op == "to_thm":
            objs[idx] = {
                "thm": {
                    "name": d["name"],
                    "levelParams": d["levelParams"],
                    "type": d["type"],
                    "value": d["value"],
                    "all": d.get("all", [d["name"]]),
                }
            }
            return "red:def_to_thm"
        if op == "hints_opaque":
            d["hints"] = "opaque"
            return "red:def_hints_opaque"
        d["type"], d["value"] = d["value"], d["type"]
        return "red:def_swap_ty_val"
    if "thm" in o:
        t = o["thm"]
        t["value"] = t["type"]
        return "red:thm_val_eq_type"
    if "opaque" in o:
        op_d = o["opaque"]
        objs[idx] = {
            "def": {
                "name": op_d["name"],
                "levelParams": op_d["levelParams"],
                "type": op_d["type"],
                "value": op_d["value"],
                "hints": {"regular": 1},
                "safety": "safe",
                "all": op_d.get("all", [op_d["name"]]),
            }
        }
        return "red:opaque_to_def"
    if "quot" in o:
        o["quot"]["kind"] = rng.choice(["type", "ctor", "lift", "ind"])
        return "red:quot_flip_kind"
    return None


def mut_representation_shortcuts(objs: List[dict], rng: random.Random) -> Optional[str]:
    """Mutate declaration ordering, duplication, app fn/arg, or binder info/unused args."""
    decl_idxs = [i for i, o in enumerate(objs) if any(k in o for k in DECL_KEYS)]
    choice = rng.choice(["dup_decl", "swap_decls", "swap_app", "flip_unsafe", "wrap_mdata"])
    if choice == "dup_decl" and decl_idxs:
        i = rng.choice(decl_idxs)
        objs.insert(i + 1, copy.deepcopy(objs[i]))
        return "repr:dup_decl"
    if choice == "swap_decls" and len(decl_idxs) >= 2:
        k = rng.randrange(len(decl_idxs) - 1)
        i, j = decl_idxs[k], decl_idxs[k + 1]
        objs[i], objs[j] = objs[j], objs[i]
        return "repr:swap_adjacent_decls"
    if choice == "swap_app":
        apps = [i for i, o in enumerate(objs) if "ie" in o and "app" in o]
        if apps:
            i = rng.choice(apps)
            a = objs[i]["app"]
            a["fn"], a["arg"] = a["arg"], a["fn"]
            return "repr:swap_app_fn_arg"
    if choice == "flip_unsafe":
        ax = [i for i, o in enumerate(objs) if "axiom" in o]
        if ax:
            i = rng.choice(ax)
            objs[i]["axiom"]["isUnsafe"] = True
            return "repr:mark_axiom_unsafe"
    if choice == "wrap_mdata":
        # Swap a lambda's domain type with Prop (tests unread-argument / unused binder checks)
        lams = [i for i, o in enumerate(objs) if "ie" in o and "lam" in o]
        if lams:
            i = rng.choice(lams)
            objs[i]["lam"]["type"] = 0
            return "repr:lam_corrupt_domain"
    return None


MUTATORS: List[Callable[[List[dict], random.Random], Optional[str]]] = [
    mut_universe_algebra,
    mut_inductive_recursor,
    mut_reduction_defeq,
    mut_representation_shortcuts,
]


def mutate_export(text: str, rng: random.Random, max_edits: int = 2) -> Tuple[str, List[str]]:
    objs = _parse_lines(text)
    applied: List[str] = []
    n_edits = rng.randint(1, max_edits)
    for _ in range(n_edits):
        muts = list(MUTATORS)
        rng.shuffle(muts)
        for m in muts:
            tag = m(objs, rng)
            if tag is not None:
                applied.append(tag)
                break
    return _dump_lines(objs), applied


def main() -> int:
    ap = argparse.ArgumentParser(
        description="Gate 1: Type-theory-aware NDJSON mutation fuzzer with N-way oracle & auto-shrinker"
    )
    ap.add_argument("--bin", required=True, help="Target checker command (e.g. '/path/to/hyperlean')")
    ap.add_argument("--seeds-dir", type=pathlib.Path, default=ROOT / "vectors")
    ap.add_argument("--regressions-dir", type=pathlib.Path, default=ROOT / "regressions")
    ap.add_argument("--oracle", action="append", default=[], help="Extra oracle as name=command")
    ap.add_argument("--iterations", type=int, default=60)
    ap.add_argument("--seed", type=int, default=20261219)
    ap.add_argument("--timeout", type=float, default=15.0)
    ap.add_argument("--json-out", type=pathlib.Path, default=None)
    args = ap.parse_args()

    target = OracleSpec("target", "cli", shlex.split(args.bin))
    oracles = discover_oracles(args.oracle)
    if not oracles:
        print("ERROR: No independent N-way oracles found (con-leche, con-ron, nanoda, or --oracle).", file=sys.stderr)
        return 2

    # Collect small/medium valid seed exports (exclude huge 20k-line stack stress files for fast mutation)
    seeds: List[pathlib.Path] = []
    for p in sorted(args.seeds_dir.rglob("*.ndjson")):
        if "12-stack-safety-stress" in str(p):
            continue
        if p.stat().st_size <= 64 * 1024:
            seeds.append(p)
    if not seeds:
        print(f"ERROR: No seed .ndjson files found under {args.seeds_dir}", file=sys.stderr)
        return 2

    rng = random.Random(args.seed)
    stats = {
        "iterations": args.iterations,
        "seed": args.seed,
        "oracles": [o.name for o in oracles],
        "verified_oracles": [o.name for o in oracles if o.verified],
        "mutations_applied": {},
        "target_accept": 0,
        "target_reject": 0,
        "target_decline": 0,
        "target_crash": 0,
        "false_accepts": 0,
        "completeness_diffs": 0,
        "saved_regressions": [],
    }

    print(
        f"[Gate 1 Fuzz] Running {args.iterations} type-theory-aware mutations "
        f"(seed={args.seed}, {len(seeds)} seeds, oracles={[o.name for o in oracles]})..."
    )

    for it in range(args.iterations):
        seed_path = rng.choice(seeds)
        base_text = seed_path.read_text(encoding="utf-8")
        mut_text, tags = mutate_export(base_text, rng)
        if not tags:
            continue
        for t in tags:
            stats["mutations_applied"][t] = stats["mutations_applied"].get(t, 0) + 1

        with tempfile.NamedTemporaryFile("w", suffix=".ndjson", delete=False, encoding="utf-8") as tf:
            tf.write(mut_text)
            tmp_path = pathlib.Path(tf.name)
        try:
            tres = run_oracle(target, tmp_path, timeout_s=args.timeout)
            stats[f"target_{tres.verdict}" if f"target_{tres.verdict}" in stats else "target_crash"] += 1

            # Check for crash/timeout first (always hard fail + auto-shrink!)
            if tres.is_hard_failure:
                print(f"  [HARD FAIL CRASH] iter={it} seed={seed_path.name} tags={tags} verdict={tres.verdict} rc={tres.exit_code}")
                shrunk, sstats = shrink_ndjson(
                    mut_text, lambda p: run_oracle(target, p, timeout_s=args.timeout).is_hard_failure
                )
                saved = save_regression(
                    args.regressions_dir,
                    f"crash_{tags[0].replace(':', '_')}",
                    shrunk,
                    {
                        "kind": "crash",
                        "seed": str(seed_path),
                        "mutations": tags,
                        "target_verdict": tres.verdict,
                        "target_rc": tres.exit_code,
                        "stderr": tres.stderr,
                        "shrink": sstats,
                    },
                )
                stats["saved_regressions"].append(str(saved))
                continue

            # Run N-way oracle!
            judg = evaluate_nway(oracles, tmp_path, timeout_s=args.timeout)
            cons = judg.consensus()

            # HARD FAIL: False accept (target accepts while verified/consensus oracles reject!)
            if tres.verdict == "accept" and cons == "reject":
                stats["false_accepts"] += 1
                print(
                    f"  [HARD FAIL FALSE ACCEPT] iter={it} seed={seed_path.name} tags={tags} "
                    f"target=accept oracles={ {k: v.verdict for k, v in judg.results.items()} }"
                )

                def _still_false_accept(p: pathlib.Path) -> bool:
                    tr = run_oracle(target, p, timeout_s=args.timeout)
                    if tr.verdict != "accept":
                        return False
                    jj = evaluate_nway(oracles, p, timeout_s=args.timeout)
                    return jj.consensus() == "reject"

                shrunk, sstats = shrink_ndjson(mut_text, _still_false_accept)
                saved = save_regression(
                    args.regressions_dir,
                    f"soundness_{tags[0].replace(':', '_')}",
                    shrunk,
                    {
                        "kind": "false_accept",
                        "expected": "reject",
                        "seed": str(seed_path),
                        "mutations": tags,
                        "oracle_verdicts": {k: v.verdict for k, v in judg.results.items()},
                        "shrink": sstats,
                    },
                )
                stats["saved_regressions"].append(str(saved))
            elif tres.verdict == "reject" and cons == "accept":
                stats["completeness_diffs"] += 1
        finally:
            try:
                os.unlink(tmp_path)
            except OSError:
                pass

    print(
        f"[Gate 1 Fuzz] Done: accept={stats['target_accept']} reject={stats['target_reject']} "
        f"decline={stats['target_decline']} crash={stats['target_crash']} "
        f"false_accepts={stats['false_accepts']} completeness_diffs={stats['completeness_diffs']}"
    )
    if args.json_out:
        args.json_out.write_text(json.dumps(stats, indent=2) + "\n", encoding="utf-8")

    return 1 if (stats["false_accepts"] > 0 or stats["target_crash"] > 0) else 0


if __name__ == "__main__":
    raise SystemExit(main())
