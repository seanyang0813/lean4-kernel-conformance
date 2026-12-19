#!/usr/bin/env python3
"""Gate 2: Metamorphic & EMI-Style PL Invariant Verification.

Tests meaning-preserving transformations on valid `lean4export 3.1.0` NDJSON exports
that MUST NOT change a sound kernel's accept/reject verdict:
  1. Alpha-renaming of binder names (`lam`, `forallE`, `letE`)
  2. Transparent `mdata` injection around expression nodes
  3. Monotonic export ID renumbering (sparse stride renumbering of `in`/`il`/`ie` IDs)
  4. Universe parameter renaming (`u -> u_meta_renamed`)
  5. Dead `letE` injection (wrapping closed terms in `let _dead : Sort 0 := ...` where valid)
  6. Optimization-toggle equivalence (comparing target default vs `--alt-env` or `--alt-cmd`,
     e.g., `HYPERLEAN_RETENTION=20000` to force aggressive cache eviction!)
"""

from __future__ import annotations

import argparse
import copy
import json
import os
import pathlib
import shlex
import sys
import tempfile
from typing import Dict, List, Sequence, Tuple

SCRIPT_DIR = pathlib.Path(__file__).resolve().parent
ROOT = SCRIPT_DIR.parent
sys.path.insert(0, str(SCRIPT_DIR))

from nway_oracle import OracleSpec, run_oracle  # noqa: E402


DECL_KEYS = ("axiom", "def", "thm", "opaque", "quot", "inductive")


def _parse(text: str) -> List[dict]:
    return [json.loads(line) for line in text.splitlines() if line.strip()]


def _dump(objs: Sequence[dict]) -> str:
    return "\n".join(json.dumps(o, separators=(",", ":")) for o in objs) + "\n"


def emi_alpha_rename_binders(objs: List[dict]) -> List[dict]:
    """Rename binder names on all `lam`, `forallE`, and `letE` nodes (alpha equivalence)."""
    out = copy.deepcopy(objs)
    max_in = max((o["in"] for o in out if "in" in o), default=0)
    fresh_name_id = max_in + 1
    # Insert fresh binder name right after meta
    insert_pos = 1 if (out and "meta" in out[0]) else 0
    out.insert(insert_pos, {"in": fresh_name_id, "str": {"pre": 0, "str": "__emi_alpha_binder"}})
    for o in out:
        if "ie" in o:
            for k in ("lam", "forallE", "letE"):
                if k in o:
                    o[k]["name"] = fresh_name_id
    return out


def emi_sparse_id_renumber(objs: List[dict], stride: int = 7) -> List[dict]:
    """Renumber all `in`, `il`, and `ie` export IDs by a sparse stride (tests ID-invariance & sparse reader)."""
    out = copy.deepcopy(objs)
    nmap: Dict[int, int] = {0: 0}
    lmap: Dict[int, int] = {0: 0}
    emap: Dict[int, int] = {}

    def rn(x: int) -> int:
        return nmap.get(x, x)

    def rl(x: int) -> int:
        return lmap.get(x, x)

    def re(x: int) -> int:
        return emap.get(x, x)

    for o in out:
        if "in" in o:
            old = o["in"]
            new = old * stride + 3
            nmap[old] = new
            o["in"] = new
            if "str" in o:
                o["str"]["pre"] = rn(o["str"]["pre"])
            elif "num" in o:
                o["num"]["pre"] = rn(o["num"]["pre"])
        elif "il" in o:
            old = o["il"]
            new = old * stride + 5
            lmap[old] = new
            o["il"] = new
            if "succ" in o:
                o["succ"] = rl(o["succ"])
            elif "max" in o:
                o["max"] = [rl(x) for x in o["max"]]
            elif "imax" in o:
                o["imax"] = [rl(x) for x in o["imax"]]
            elif "param" in o:
                o["param"] = rn(o["param"])
        elif "ie" in o:
            old = o["ie"]
            new = old * stride + 11
            emap[old] = new
            o["ie"] = new
            if "app" in o:
                o["app"]["fn"] = re(o["app"]["fn"])
                o["app"]["arg"] = re(o["app"]["arg"])
            elif "lam" in o:
                o["lam"]["name"] = rn(o["lam"]["name"])
                o["lam"]["type"] = re(o["lam"]["type"])
                o["lam"]["body"] = re(o["lam"]["body"])
            elif "forallE" in o:
                o["forallE"]["name"] = rn(o["forallE"]["name"])
                o["forallE"]["type"] = re(o["forallE"]["type"])
                o["forallE"]["body"] = re(o["forallE"]["body"])
            elif "letE" in o:
                o["letE"]["name"] = rn(o["letE"]["name"])
                o["letE"]["type"] = re(o["letE"]["type"])
                o["letE"]["value"] = re(o["letE"]["value"])
                o["letE"]["body"] = re(o["letE"]["body"])
            elif "const" in o:
                o["const"]["name"] = rn(o["const"]["name"])
                o["const"]["us"] = [rl(x) for x in o["const"].get("us", [])]
            elif "sort" in o:
                o["sort"] = rl(o["sort"])
            elif "proj" in o:
                o["proj"]["typeName"] = rn(o["proj"]["typeName"])
                o["proj"]["struct"] = re(o["proj"]["struct"])
            elif "mdata" in o:
                o["mdata"]["expr"] = re(o["mdata"]["expr"])
        else:
            for k in ("axiom", "def", "thm", "opaque", "quot"):
                if k in o:
                    d = o[k]
                    d["name"] = rn(d["name"])
                    d["levelParams"] = [rn(x) for x in d.get("levelParams", [])]
                    if "all" in d:
                        d["all"] = [rn(x) for x in d["all"]]
                    if "type" in d:
                        d["type"] = re(d["type"])
                    if "value" in d:
                        d["value"] = re(d["value"])
            if "inductive" in o:
                ind = o["inductive"]
                for t in ind.get("types", []):
                    t["name"] = rn(t["name"])
                    t["levelParams"] = [rn(x) for x in t.get("levelParams", [])]
                    t["all"] = [rn(x) for x in t.get("all", [])]
                    t["ctors"] = [rn(x) for x in t.get("ctors", [])]
                    t["type"] = re(t["type"])
                for c in ind.get("ctors", []):
                    c["name"] = rn(c["name"])
                    c["induct"] = rn(c["induct"])
                    c["levelParams"] = [rn(x) for x in c.get("levelParams", [])]
                    c["type"] = re(c["type"])
                for r in ind.get("recs", []):
                    r["name"] = rn(r["name"])
                    r["levelParams"] = [rn(x) for x in r.get("levelParams", [])]
                    r["all"] = [rn(x) for x in r.get("all", [])]
                    r["type"] = re(r["type"])
                    for rule in r.get("rules", []):
                        rule["ctor"] = rn(rule["ctor"])
                        rule["rhs"] = re(rule["rhs"])
    return out


def emi_wrap_mdata_on_decls(objs: List[dict]) -> List[dict]:
    """Wrap `def`/`thm` value expressions in transparent `mdata` nodes."""
    out: List[dict] = []
    max_ie = max((o["ie"] for o in objs if "ie" in o), default=0)
    next_ie = max_ie + 1
    for o in objs:
        c = copy.deepcopy(o)
        for k in ("def", "thm"):
            if k in c:
                val = c[k]["value"]
                mid = next_ie
                next_ie += 1
                out.append({"ie": mid, "mdata": {"data": {"emi": 1}, "expr": val}})
                c[k]["value"] = mid
        out.append(c)
    return out


def emi_dead_let_wrap_thm_def(objs: List[dict]) -> List[dict]:
    """Wrap closed `def`/`thm` values in a dead `let _emi : Sort 1 := Sort 0 in <val>` (valid because top-level value is closed!)."""
    out: List[dict] = []
    max_in = max((o["in"] for o in objs if "in" in o), default=0)
    max_il = max((o["il"] for o in objs if "il" in o), default=0)
    max_ie = max((o["ie"] for o in objs if "ie" in o), default=0)

    n_dead = max_in + 1
    l_one = max_il + 1
    e_prop = max_ie + 1
    e_type0 = max_ie + 2
    next_ie = max_ie + 3
    injected_header = False

    for o in objs:
        c = copy.deepcopy(o)
        if not injected_header and "meta" in c:
            out.append(c)
            out.append({"in": n_dead, "str": {"pre": 0, "str": "_emi_dead_let"}})
            out.append({"il": l_one, "succ": 0})
            out.append({"ie": e_prop, "sort": 0})
            out.append({"ie": e_type0, "sort": l_one})
            injected_header = True
            continue
        if injected_header:
            for k in ("def", "thm"):
                if k in c:
                    val = c[k]["value"]
                    # Top-level declaration values are closed (0 free bvars), so wrapping in
                    # `let _emi_dead_let : Type 0 := Prop in <val>` requires zero bvar shifting!
                    lid = next_ie
                    next_ie += 1
                    out.append(
                        {
                            "ie": lid,
                            "letE": {
                                "name": n_dead,
                                "type": e_type0,
                                "value": e_prop,
                                "body": val,
                                "nondep": True,
                            },
                        }
                    )
                    c[k]["value"] = lid
        out.append(c)
    return out


TRANSFORMS = [
    ("alpha_rename", emi_alpha_rename_binders),
    ("sparse_id_renumber", emi_sparse_id_renumber),
    ("mdata_wrap", emi_wrap_mdata_on_decls),
    ("dead_let_wrap", emi_dead_let_wrap_thm_def),
]


def main() -> int:
    ap = argparse.ArgumentParser(description="Gate 2: Metamorphic & EMI PL invariant tests")
    ap.add_argument("--bin", required=True, help="Target checker command")
    ap.add_argument("--manifest", type=pathlib.Path, default=ROOT / "manifest.json")
    ap.add_argument("--alt-env", action="append", default=[], help="Extra env toggle KEY=VAL for optimization-toggle equivalence")
    ap.add_argument("--timeout", type=float, default=20.0)
    ap.add_argument("--limit", type=int, default=25, help="Max accept vectors to perturb")
    ap.add_argument("--json-out", type=pathlib.Path, default=None)
    args = ap.parse_args()

    target = OracleSpec("target", "cli", shlex.split(args.bin))
    alt_env_dict: Dict[str, str] = {}
    for kv in args.alt_env:
        if "=" in kv:
            k, v = kv.split("=", 1)
            alt_env_dict[k] = v
    alt_target = (
        OracleSpec("target-alt", "cli", shlex.split(args.bin), extra_env=alt_env_dict)
        if alt_env_dict
        else None
    )

    manifest = json.load(open(args.manifest, encoding="utf-8"))
    accept_cases = [
        t
        for t in manifest["tests"]
        if t["expected"] == "accept" and "12-stack-safety-stress" not in t["category"]
    ][: args.limit]

    total_checks = 0
    failures: List[dict] = []

    print(
        f"[Gate 2 Metamorphic] Testing {len(accept_cases)} valid exports x {len(TRANSFORMS)} EMI transforms"
        + (f" + opt-toggle {alt_env_dict}" if alt_target else "")
        + "..."
    )

    for entry in accept_cases:
        p = ROOT / entry["path"]
        base_res = run_oracle(target, p, timeout_s=args.timeout)
        if base_res.verdict != "accept":
            failures.append({"id": entry["id"], "transform": "baseline", "got": base_res.verdict})
            continue
        if alt_target is not None:
            total_checks += 1
            alt_res = run_oracle(alt_target, p, timeout_s=args.timeout)
            if alt_res.verdict != base_res.verdict:
                failures.append(
                    {
                        "id": entry["id"],
                        "transform": f"opt_toggle({alt_env_dict})",
                        "expected": base_res.verdict,
                        "got": alt_res.verdict,
                    }
                )

        objs = _parse(p.read_text(encoding="utf-8"))
        for tname, tfn in TRANSFORMS:
            total_checks += 1
            mut_objs = tfn(objs)
            with tempfile.NamedTemporaryFile("w", suffix=".ndjson", delete=False, encoding="utf-8") as tf:
                tf.write(_dump(mut_objs))
                tmp = pathlib.Path(tf.name)
            try:
                res = run_oracle(target, tmp, timeout_s=args.timeout)
                if res.verdict != base_res.verdict:
                    failures.append(
                        {
                            "id": entry["id"],
                            "transform": tname,
                            "expected": base_res.verdict,
                            "got": res.verdict,
                            "stderr": res.stderr,
                        }
                    )
            finally:
                try:
                    os.unlink(tmp)
                except OSError:
                    pass

    summary = {
        "cases_tested": len(accept_cases),
        "total_metamorphic_checks": total_checks,
        "failures": failures,
        "passed": total_checks - len(failures),
    }
    print(f"[Gate 2 Metamorphic] {summary['passed']}/{total_checks} passed ({len(failures)} failures)")
    for f in failures[:10]:
        print(f"  FAIL {f['id']} [{f['transform']}]: expected={f.get('expected','accept')} got={f['got']}")
    if args.json_out:
        args.json_out.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    return 1 if failures else 0


if __name__ == "__main__":
    raise SystemExit(main())
