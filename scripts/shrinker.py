#!/usr/bin/env python3
"""Automatic Delta-Shrinker for Lean 4 `lean4export 3.1.0` NDJSON exports.

Given a failing `.ndjson` export (a soundness discrepancy or crash) and a predicate
`still_fails(path) -> bool`, minimizes the export into the smallest self-contained
reproducer via three deterministic phases:
  1. Declaration dependency slicing (reverse-BFS / ddmin over top-level declarations,
     keeping only declarations needed to preserve the failure).
  2. Prefix / suffix declaration pruning (binary search + 1-minimal ddmin).
  3. Unused expression, level, and name GC (drops unreferenced `ie`/`il`/`in` records
     not transitively reachable from surviving declarations).

Saves the shrunk reproducer and a `.meta.json` report into `regressions/`.
"""

from __future__ import annotations

import hashlib
import json
import os
import pathlib
import tempfile
from typing import Callable, Dict, Iterable, List, Optional, Set, Tuple


DECL_KEYS = ("axiom", "def", "thm", "opaque", "quot", "inductive")


def _parse_records(text: str) -> List[Tuple[str, dict]]:
    out: List[Tuple[str, dict]] = []
    for raw in text.splitlines():
        s = raw.strip()
        if not s:
            continue
        try:
            out.append((s, json.loads(s)))
        except json.JSONDecodeError:
            # Preserve malformed lines verbatim if shrinking a parser crash
            out.append((s, {}))
    return out


def _is_decl(obj: dict) -> bool:
    return any(k in obj for k in DECL_KEYS)


def _collect_refs_in_expr(
    eobj: dict, exprs: Set[int], levels: Set[int], names: Set[int]
) -> None:
    if "app" in eobj:
        exprs.add(eobj["app"]["fn"])
        exprs.add(eobj["app"]["arg"])
    elif "lam" in eobj:
        names.add(eobj["lam"]["name"])
        exprs.add(eobj["lam"]["type"])
        exprs.add(eobj["lam"]["body"])
    elif "forallE" in eobj:
        names.add(eobj["forallE"]["name"])
        exprs.add(eobj["forallE"]["type"])
        exprs.add(eobj["forallE"]["body"])
    elif "letE" in eobj:
        names.add(eobj["letE"]["name"])
        exprs.add(eobj["letE"]["type"])
        exprs.add(eobj["letE"]["value"])
        exprs.add(eobj["letE"]["body"])
    elif "const" in eobj:
        names.add(eobj["const"]["name"])
        levels.update(eobj["const"].get("us", []))
    elif "sort" in eobj:
        levels.add(eobj["sort"])
    elif "proj" in eobj:
        names.add(eobj["proj"]["typeName"])
        exprs.add(eobj["proj"]["struct"])
    elif "mdata" in eobj:
        exprs.add(eobj["mdata"]["expr"])


def _collect_refs_in_decl(
    obj: dict, exprs: Set[int], levels: Set[int], names: Set[int]
) -> None:
    for k in ("axiom", "def", "thm", "opaque", "quot"):
        if k in obj:
            d = obj[k]
            names.add(d["name"])
            names.update(d.get("levelParams", []))
            names.update(d.get("all", []))
            if "type" in d:
                exprs.add(d["type"])
            if "value" in d:
                exprs.add(d["value"])
    if "inductive" in obj:
        ind = obj["inductive"]
        for t in ind.get("types", []):
            names.add(t["name"])
            names.update(t.get("levelParams", []))
            names.update(t.get("all", []))
            names.update(t.get("ctors", []))
            exprs.add(t["type"])
        for c in ind.get("ctors", []):
            names.add(c["name"])
            names.add(c["induct"])
            names.update(c.get("levelParams", []))
            exprs.add(c["type"])
        for r in ind.get("recs", []):
            names.add(r["name"])
            names.update(r.get("levelParams", []))
            names.update(r.get("all", []))
            exprs.add(r["type"])
            for rule in r.get("rules", []):
                names.add(rule["ctor"])
                exprs.add(rule["rhs"])


def gc_unused_records(records: List[Tuple[str, dict]]) -> List[Tuple[str, dict]]:
    """Garbage-collect `ie`, `il`, `in` records not transitively referenced by surviving declarations."""
    expr_map: Dict[int, dict] = {}
    level_map: Dict[int, dict] = {}
    name_map: Dict[int, dict] = {}

    need_e: Set[int] = set()
    need_l: Set[int] = set()
    need_n: Set[int] = set()

    for _, obj in records:
        if "ie" in obj:
            expr_map[obj["ie"]] = obj
        elif "il" in obj:
            level_map[obj["il"]] = obj
        elif "in" in obj:
            name_map[obj["in"]] = obj
        elif _is_decl(obj):
            _collect_refs_in_decl(obj, need_e, need_l, need_n)

    # Fixed-point closure over exprs -> levels/names
    work_e = list(need_e)
    while work_e:
        eid = work_e.pop()
        eobj = expr_map.get(eid)
        if not eobj:
            continue
        before = len(need_e)
        _collect_refs_in_expr(eobj, need_e, need_l, need_n)
        if len(need_e) > before:
            # Find newly added expr ids
            for nxt in _direct_expr_children(eobj):
                if nxt in expr_map:
                    work_e.append(nxt)

    # Fixed-point closure over levels
    work_l = list(need_l)
    seen_l: Set[int] = set()
    while work_l:
        lid = work_l.pop()
        if lid in seen_l or lid == 0:
            continue
        seen_l.add(lid)
        lobj = level_map.get(lid)
        if not lobj:
            continue
        if "succ" in lobj:
            need_l.add(lobj["succ"])
            work_l.append(lobj["succ"])
        elif "max" in lobj:
            for c in lobj["max"]:
                need_l.add(c)
                work_l.append(c)
        elif "imax" in lobj:
            for c in lobj["imax"]:
                need_l.add(c)
                work_l.append(c)
        elif "param" in lobj:
            need_n.add(lobj["param"])

    # Fixed-point closure over names
    work_n = list(need_n)
    seen_n: Set[int] = set()
    while work_n:
        nid = work_n.pop()
        if nid in seen_n or nid == 0:
            continue
        seen_n.add(nid)
        nobj = name_map.get(nid)
        if not nobj:
            continue
        if "str" in nobj:
            pre = nobj["str"]["pre"]
            need_n.add(pre)
            work_n.append(pre)
        elif "i" in nobj and isinstance(nobj["i"], dict) and "pre" in nobj["i"]:
            pre = nobj["i"]["pre"]
            need_n.add(pre)
            work_n.append(pre)
        elif "num" in nobj:
            pre = nobj["num"]["pre"]
            need_n.add(pre)
            work_n.append(pre)

    kept: List[Tuple[str, dict]] = []
    for raw, obj in records:
        if "meta" in obj or not obj or _is_decl(obj):
            kept.append((raw, obj))
        elif "ie" in obj and obj["ie"] in need_e:
            kept.append((raw, obj))
        elif "il" in obj and obj["il"] in need_l:
            kept.append((raw, obj))
        elif "in" in obj and obj["in"] in need_n:
            kept.append((raw, obj))
    return kept


def _direct_expr_children(eobj: dict) -> Iterable[int]:
    if "app" in eobj:
        return (eobj["app"]["fn"], eobj["app"]["arg"])
    if "lam" in eobj:
        return (eobj["lam"]["type"], eobj["lam"]["body"])
    if "forallE" in eobj:
        return (eobj["forallE"]["type"], eobj["forallE"]["body"])
    if "letE" in eobj:
        return (eobj["letE"]["type"], eobj["letE"]["value"], eobj["letE"]["body"])
    if "proj" in eobj:
        return (eobj["proj"]["struct"],)
    if "mdata" in eobj:
        return (eobj["mdata"]["expr"],)
    return ()


def _test_records(
    records: List[Tuple[str, dict]],
    predicate: Callable[[pathlib.Path], bool],
    scratch_dir: Optional[pathlib.Path] = None,
) -> bool:
    payload = "\n".join(r for r, _ in records) + "\n"
    dir_arg = str(scratch_dir) if scratch_dir is not None else None
    if scratch_dir is not None:
        scratch_dir.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(
        "w", suffix=".ndjson", delete=False, encoding="utf-8", dir=dir_arg
    ) as tf:
        tf.write(payload)
        tmp = pathlib.Path(tf.name)
    try:
        return predicate(tmp)
    finally:
        try:
            os.unlink(tmp)
        except OSError:
            pass


def shrink_ndjson(
    text: str,
    predicate: Callable[[pathlib.Path], bool],
    *,
    max_checks: int = 80,
    scratch_dir: Optional[pathlib.Path] = None,
) -> Tuple[str, dict]:
    """Delta-shrink an NDJSON export while preserving `predicate(path) == True`."""
    records = _parse_records(text)
    orig_lines = len(records)
    checks = 0

    def check(cand: List[Tuple[str, dict]]) -> bool:
        nonlocal checks
        if checks >= max_checks:
            return False
        checks += 1
        return _test_records(cand, predicate, scratch_dir=scratch_dir)

    # Identify declaration line indices
    decl_indices = [i for i, (_, obj) in enumerate(records) if _is_decl(obj)]
    orig_decls = len(decl_indices)

    # Phase 1: Binary prefix shrink on declarations (often the failing decl is earlier than EOF)
    if len(decl_indices) > 1:
        lo, hi = 1, len(decl_indices)
        while lo < hi:
            mid = (lo + hi) // 2
            keep_decls = set(decl_indices[:mid])
            cand = [
                rec for i, rec in enumerate(records) if (not _is_decl(rec[1])) or (i in keep_decls)
            ]
            if check(cand):
                hi = mid
            else:
                lo = mid + 1
        if hi < len(decl_indices):
            keep_decls = set(decl_indices[:hi])
            records = [
                rec for i, rec in enumerate(records) if (not _is_decl(rec[1])) or (i in keep_decls)
            ]
            decl_indices = [i for i, (_, obj) in enumerate(records) if _is_decl(obj)]

    # Phase 2: ddmin over declarations (chunks of size n/2, n/4, ..., 1)
    active_decls = list(decl_indices)
    granularity = 2
    while len(active_decls) > 1 and checks < max_checks:
        chunk_size = max(1, len(active_decls) // granularity)
        reduced = False
        idx = 0
        while idx < len(active_decls) and checks < max_checks:
            drop = set(active_decls[idx : idx + chunk_size])
            cand_decls = [d for d in active_decls if d not in drop]
            if not cand_decls:
                idx += chunk_size
                continue
            cand_set = set(cand_decls)
            cand = [
                rec for i, rec in enumerate(records) if (not _is_decl(rec[1])) or (i in cand_set)
            ]
            if check(cand):
                active_decls = cand_decls
                reduced = True
                break
            idx += chunk_size
        if not reduced:
            if chunk_size == 1:
                break
            granularity = min(len(active_decls), granularity * 2)

    keep_set = set(active_decls)
    records = [rec for i, rec in enumerate(records) if (not _is_decl(rec[1])) or (i in keep_set)]

    # Phase 3: Garbage-collect unreferenced expressions, levels, and names
    gced = gc_unused_records(records)
    if len(gced) < len(records) and check(gced):
        records = gced

    shrunk_text = "\n".join(r for r, _ in records) + "\n"
    stats = {
        "orig_lines": orig_lines,
        "shrunk_lines": len(records),
        "orig_decls": orig_decls,
        "shrunk_decls": sum(1 for _, obj in records if _is_decl(obj)),
        "shrink_checks": checks,
    }
    return shrunk_text, stats


def save_regression(
    regressions_dir: pathlib.Path,
    tag: str,
    ndjson_text: str,
    metadata: dict,
) -> pathlib.Path:
    """Persist a shrunk reproducer into `regressions/` keyed by content hash (deduplicated)."""
    regressions_dir.mkdir(parents=True, exist_ok=True)
    digest = hashlib.sha256(ndjson_text.encode("utf-8")).hexdigest()[:12]
    stem = f"{tag}_{digest}"
    nd_path = regressions_dir / f"{stem}.ndjson"
    meta_path = regressions_dir / f"{stem}.meta.json"
    nd_path.write_text(ndjson_text, encoding="utf-8")
    meta_path.write_text(json.dumps(metadata, indent=2) + "\n", encoding="utf-8")
    return nd_path
