#!/usr/bin/env python3
"""Empirical adversarial hill-climb pipeline for Lean 4 kernel conformance.

1. `--mine-arena`: Fetches live (4.38) and archived (round/2026-12) Lean Kernel Arena
   `results.json`, clusters failures by test family, separates genuine soundness kills
   from `bad-prelude` declines, and prints top Soundness / Completeness / Crash killers.
2. Evaluates a bank of 8 interacting adversarial candidate hypotheses (`hc_01`..`hc_08`)
   across all specified checkers + bundled verified oracles (`con-leche`, `con-ron`, `nanoda`)
   and scores each candidate on 3 separate metrics:
     - Soundness kills (false accepts)
     - Completeness kills (false rejects)
     - Crashes & Promotion verdict (`PROMOTE` vs `KEEP_CANDIDATE`)
"""

from __future__ import annotations

import argparse
import json
import pathlib
import sys
import tempfile
import urllib.request
from collections import defaultdict
from typing import Callable, List, Tuple

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))

from generator.ndjson_builder import ExportBuilder  # noqa: E402
from generator.suites_core import emit_pair_struct  # noqa: E402
from scripts.nway_oracle import OracleSpec, discover_oracles, run_oracle  # noqa: E402


# ---------------------------------------------------------------------------
# 1. Empirical Arena Miner
# ---------------------------------------------------------------------------

ARENA_URLS = [
    ("LIVE (4.38 / 3.2.0)", "https://arena.lean-lang.org/results.json"),
    ("ROUND 2026-12 (4.36 / 3.1.0)", "https://arena.lean-lang.org/round/2026-12/results.json"),
]


def mine_arena() -> dict:
    summary = {}
    for label, url in ARENA_URLS:
        try:
            d = json.loads(urllib.request.urlopen(url, timeout=15).read())
        except Exception as e:
            print(f"[mine-arena] WARNING: failed to fetch {url}: {e}")
            continue
        tests = {t["name"]: t for t in d["tests"]}
        soundness_kills = defaultdict(list)
        completeness_kills = defaultdict(list)
        crash_kills = defaultdict(list)
        declines_by_family = defaultdict(int)
        for r in d["results"]:
            t = tests[r["test"]]
            exp = t.get("outcome")
            corr = r.get("correctness")
            st = r.get("status")
            c = r["checker"]
            fam = r["test"].split("/")[0] if "/" in r["test"] else "corpus"
            if corr == "declined":
                declines_by_family[fam] += 1
            elif corr == "incorrect" and exp == "reject":
                soundness_kills[r["test"]].append(c)
            elif corr == "incorrect" and exp == "accept":
                completeness_kills[r["test"]].append(c)
            elif st in ("crash", "timeout", "error") or (r.get("exit_code") or 0) < 0:
                crash_kills[r["test"]].append(f"{c}({st})")

        print(f"\n=== Arena Mine: {label} ({len(d['checkers'])} checkers, {len(tests)} tests) ===")
        print(f"  Soundness killers (false accepts): {len(soundness_kills)} tests")
        for tid, cs in sorted(soundness_kills.items(), key=lambda kv: -len(kv[1]))[:10]:
            print(f"    {len(cs):2d}x  {tid:44s} -> {cs[:5]}")
        print(f"  Completeness killers (false rejects): {len(completeness_kills)} tests")
        for tid, cs in sorted(completeness_kills.items(), key=lambda kv: -len(kv[1]))[:6]:
            print(f"    {len(cs):2d}x  {tid:44s} -> {cs[:5]}")
        print(f"  Crash/timeout killers: {len(crash_kills)} tests (top 5)")
        for tid, cs in sorted(crash_kills.items(), key=lambda kv: -len(kv[1]))[:5]:
            print(f"    {len(cs):2d}x  {tid:44s} -> {cs[:4]}")
        print(f"  Intentional declines by family: {dict(sorted(declines_by_family.items(), key=lambda kv: -kv[1])[:5])}")
        summary[label] = {
            "soundness_killers": {k: v for k, v in soundness_kills.items()},
            "completeness_killers": {k: v for k, v in completeness_kills.items()},
        }
    return summary


# ---------------------------------------------------------------------------
# 2. 8 Interacting Adversarial Candidate Hypotheses (hc_01 .. hc_08)
# ---------------------------------------------------------------------------


def _emit_true(b: ExportBuilder, p) -> Tuple[int, int, int]:
    u_n = b.name_str(0, "u")
    lu = b.level_param(u_n)
    su = b.sort(lu)
    t_n = b.name_str(0, "True")
    intro_n = b.name_str(t_n, "intro")
    rec_n = b.name_str(t_n, "rec")
    tc, ic = b.cnst(t_n), b.cnst(intro_n)
    nm, nintro, nt = b.name_str(0, "motive"), b.name_str(0, "intro"), b.name_str(0, "t")
    motive_ty = b.forall_e(nt, tc, su)
    minor_ty = b.app(b.bvar(0), ic)
    rec_ty = b.forall_e(nm, motive_ty, b.forall_e(nintro, minor_ty, b.forall_e(nt, tc, b.app(b.bvar(2), b.bvar(0)))))
    rhs = b.lam(nm, motive_ty, b.lam(nintro, minor_ty, b.bvar(0)))
    b.add_inductive(
        types=[{"name": t_n, "levelParams": [], "type": p.prop, "numParams": 0, "numIndices": 0, "all": [t_n], "ctors": [intro_n], "numNested": 0, "isRec": False, "isUnsafe": False, "isReflexive": False}],
        ctors=[{"name": intro_n, "levelParams": [], "type": tc, "induct": t_n, "cidx": 0, "numParams": 0, "numFields": 0, "isUnsafe": False}],
        recs=[{"name": rec_n, "levelParams": [u_n], "type": rec_ty, "all": [t_n], "numParams": 0, "numIndices": 0, "numMotives": 1, "numMinors": 1, "rules": [{"ctor": intro_n, "nfields": 0, "rhs": rhs}], "k": True, "isUnsafe": False}],
    )
    return t_n, intro_n, tc


def hc_01_quot_ind_overapplied_bad() -> str:
    """Over-applied Quot.ind: predicate returns (A -> Prop), applied to mismatched witness."""
    b = ExportBuilder()
    p = b.emit_eq_and_nat()
    q = b.emit_quot_prelude(p)
    a_n, a0_n, a1_n = b.name_str(0, "A"), b.name_str(0, "a0"), b.name_str(0, "a1")
    b.add_axiom(a_n, [], p.type0)
    ac = b.cnst(a_n)
    b.add_axiom(a0_n, [], ac)
    b.add_axiom(a1_n, [], ac)
    a0, a1 = b.cnst(a0_n), b.cnst(a1_n)
    nx, ny, nq = b.name_str(0, "x"), b.name_str(0, "y"), b.name_str(0, "q")
    eq1 = b.cnst(p.eq_n, [p.l1])
    refl1 = b.cnst(p.eq_refl_n, [p.l1])
    rel = b.lam(nx, ac, b.lam(ny, ac, b.apps(eq1, [ac, b.bvar(1), b.bvar(0)])))
    q_ty = b.apps(b.cnst(q["quot_n"], [p.l1]), [ac, rel])
    # Predicate beta : Quot A rel -> Prop := fun _ => Eq A a0 a1 (false prop!)
    beta = b.lam(nq, q_ty, b.apps(eq1, [ac, a0, a1]))
    # Bad proof of ∀ a : A, beta (Quot.mk a) using Eq.refl a0 (type Eq A a0 a0 != Eq A a0 a1)
    bad_mk_pf = b.lam(nx, ac, b.apps(refl1, [ac, a0]))
    mk_a0 = b.apps(b.cnst(q["quot_mk_n"], [p.l1]), [ac, rel, a0])
    ind_app = b.apps(b.cnst(q["quot_ind_n"], [p.l1]), [ac, rel, beta, bad_mk_pf, mk_a0])
    b.add_thm(b.name_str(0, "bad_quot_ind"), [], b.apps(eq1, [ac, a0, a1]), ind_app)
    return b.finish()


def hc_02_mutual_rec_rule_proof_irrel_bad() -> str:
    """Mutual inductive version of rec-rule-proof-irrel (Arena's #1 4x killer class)."""
    b = ExportBuilder()
    p = b.emit_eq_and_nat()
    _, intro_n, true_c = _emit_true(b, p)
    intro_c = b.cnst(intro_n)
    u_n = b.name_str(0, "u")
    lu = b.level_param(u_n)
    su = b.sort(lu)
    e_n, o_n = b.name_str(0, "MEven"), b.name_str(0, "MOdd")
    ce_n, co_n = b.name_str(e_n, "mk"), b.name_str(o_n, "mk")
    re_n, ro_n = b.name_str(e_n, "rec"), b.name_str(o_n, "rec")
    ec, oc, cec, coc = b.cnst(e_n), b.cnst(o_n), b.cnst(ce_n), b.cnst(co_n)
    nh, nm1, nm2, nc1, nc2, nt = (
        b.name_str(0, "h"), b.name_str(0, "motive_1"), b.name_str(0, "motive_2"),
        b.name_str(0, "mk1"), b.name_str(0, "mk2"), b.name_str(0, "t"),
    )
    ce_ty = b.forall_e(nh, true_c, ec)
    co_ty = b.forall_e(nh, true_c, oc)
    mot1 = b.forall_e(nt, ec, su)
    mot2 = b.forall_e(nt, oc, su)
    min1 = b.forall_e(nh, true_c, b.app(b.bvar(2), b.app(cec, b.bvar(0))))
    min2 = b.forall_e(nh, true_c, b.app(b.bvar(2), b.app(coc, b.bvar(0))))
    rec1_ty = b.forall_e(nm1, mot1, b.forall_e(nm2, mot2, b.forall_e(nc1, min1, b.forall_e(nc2, min2, b.forall_e(nt, ec, b.app(b.bvar(4), b.bvar(0)))))))
    rec2_ty = b.forall_e(nm1, mot1, b.forall_e(nm2, mot2, b.forall_e(nc1, min1, b.forall_e(nc2, min2, b.forall_e(nt, oc, b.app(b.bvar(3), b.bvar(0)))))))
    # FORGED mutual rule RHS: swaps field `h` (bvar 0) for `True.intro`!
    forged_rhs1 = b.lam(nm1, mot1, b.lam(nm2, mot2, b.lam(nc1, min1, b.lam(nc2, min2, b.lam(nh, true_c, b.app(b.bvar(2), intro_c))))))
    ok_rhs2 = b.lam(nm1, mot1, b.lam(nm2, mot2, b.lam(nc1, min1, b.lam(nc2, min2, b.lam(nh, true_c, b.app(b.bvar(1), b.bvar(0)))))))
    b.add_inductive(
        types=[
            {"name": e_n, "levelParams": [], "type": p.type0, "numParams": 0, "numIndices": 0, "all": [e_n, o_n], "ctors": [ce_n], "numNested": 0, "isRec": False, "isUnsafe": False, "isReflexive": False},
            {"name": o_n, "levelParams": [], "type": p.type0, "numParams": 0, "numIndices": 0, "all": [e_n, o_n], "ctors": [co_n], "numNested": 0, "isRec": False, "isUnsafe": False, "isReflexive": False},
        ],
        ctors=[
            {"name": ce_n, "levelParams": [], "type": ce_ty, "induct": e_n, "cidx": 0, "numParams": 0, "numFields": 1, "isUnsafe": False},
            {"name": co_n, "levelParams": [], "type": co_ty, "induct": o_n, "cidx": 0, "numParams": 0, "numFields": 1, "isUnsafe": False},
        ],
        recs=[
            {"name": re_n, "levelParams": [u_n], "type": rec1_ty, "all": [e_n, o_n], "numParams": 0, "numIndices": 0, "numMotives": 2, "numMinors": 2, "rules": [{"ctor": ce_n, "nfields": 1, "rhs": forged_rhs1}, {"ctor": co_n, "nfields": 1, "rhs": ok_rhs2}], "k": False, "isUnsafe": False},
            {"name": ro_n, "levelParams": [u_n], "type": rec2_ty, "all": [e_n, o_n], "numParams": 0, "numIndices": 0, "numMotives": 2, "numMinors": 2, "rules": [{"ctor": ce_n, "nfields": 1, "rhs": forged_rhs1}, {"ctor": co_n, "nfields": 1, "rhs": ok_rhs2}], "k": False, "isUnsafe": False},
        ],
    )
    return b.finish()


def _hc_open_subst_under_lam_let(mismatch: bool) -> str:
    """Open bvar substitution under nested lam + let + pi (de Bruijn lift/shift check)."""
    b = ExportBuilder()
    p = b.emit_eq_and_nat()
    a_n = b.name_str(0, "A")
    b.add_axiom(a_n, [], p.type0)
    ac = b.cnst(a_n)
    eq1 = b.cnst(p.eq_n, [p.l1])
    refl1 = b.cnst(p.eq_refl_n, [p.l1])
    nx, ny, nz, nw = b.name_str(0, "x"), b.name_str(0, "y"), b.name_str(0, "z"), b.name_str(0, "w")
    # ∀ x y : A, Eq A ((fun z => let w := z; (fun _ => w) y) x) (x or y)
    inner = b.app(b.lam(nx, ac, b.bvar(1)), b.bvar(2))  # under x(#3), y(#2), z(#1), w(#0): returns w = x!
    lhs = b.app(b.lam(nz, ac, b.let_e(nw, ac, b.bvar(0), inner)), b.bvar(1))
    rhs = b.bvar(0) if mismatch else b.bvar(1)  # bvar 0 = y (mismatch), bvar 1 = x (ok)
    ty = b.forall_e(nx, ac, b.forall_e(ny, ac, b.apps(eq1, [ac, lhs, rhs])))
    val = b.lam(nx, ac, b.lam(ny, ac, b.apps(refl1, [ac, b.bvar(1)])))
    b.add_thm(b.name_str(0, "open_subst_bad" if mismatch else "open_subst_ok"), [], ty, val)
    return b.finish()


def hc_05_proj_of_let_mdata_ctor_ok() -> str:
    """Proj applied to a let-bound, MData-wrapped structure constructor."""
    b = ExportBuilder()
    p = b.emit_eq_and_nat()
    pr = emit_pair_struct(b, p, name="LPair", in_prop=False)
    a_n, a0_n, a1_n = b.name_str(0, "A"), b.name_str(0, "a0"), b.name_str(0, "a1")
    b.add_axiom(a_n, [], p.type0)
    ac = b.cnst(a_n)
    b.add_axiom(a0_n, [], ac)
    b.add_axiom(a1_n, [], ac)
    a0, a1 = b.cnst(a0_n), b.cnst(a1_n)
    pair_aa = b.apps(pr["ind_c"], [ac, ac])
    nx = b.name_str(0, "p")
    ctor_md = b.mdata(b.apps(pr["mk_c"], [ac, ac, a0, a1]))
    lhs = b.let_e(nx, pair_aa, ctor_md, b.proj(pr["ind_n"], 1, b.mdata(b.bvar(0))))
    eq1 = b.cnst(p.eq_n, [p.l1])
    refl1 = b.cnst(p.eq_refl_n, [p.l1])
    b.add_thm(b.name_str(0, "proj_let_mdata_ok"), [], b.apps(eq1, [ac, lhs, a1]), b.apps(refl1, [ac, a1]))
    return b.finish()


def hc_06_imax_not_comm_bad() -> str:
    """Universe constraint normalization: Sort (imax u v) != Sort (imax v u)."""
    b = ExportBuilder()
    p = b.emit_eq_and_nat()
    u_n, v_n = b.name_str(0, "u"), b.name_str(0, "v")
    lu, lv = b.level_param(u_n), b.level_param(v_n)
    im_uv = b.level_imax(lu, lv)
    im_vu = b.level_imax(lv, lu)
    lmax1 = b.level_succ(b.level_max(lu, lv))
    eq_m = b.cnst(p.eq_n, [b.level_succ(lmax1)])
    refl_m = b.cnst(p.eq_refl_n, [b.level_succ(lmax1)])
    # Sort (imax u v) : Sort (succ (imax u v)) -> attempt Eq (Sort (succ (imax u v))) (Sort (imax u v)) (Sort (imax v u))
    s_uv = b.sort(im_uv)
    s_vu = b.sort(im_vu)
    s_uv1 = b.sort(b.level_succ(im_uv))
    eq_u = b.cnst(p.eq_n, [b.level_succ(b.level_succ(im_uv))])
    refl_u = b.cnst(p.eq_refl_n, [b.level_succ(b.level_succ(im_uv))])
    b.add_thm(
        b.name_str(0, "bad_imax_comm"),
        [u_n, v_n],
        b.apps(eq_u, [s_uv1, s_uv, s_vu]),
        b.apps(refl_u, [s_uv1, s_uv]),
    )
    return b.finish()


def hc_07_unit_like_eta_param_mismatch_bad() -> str:
    """0-field parameterized structure UnitP (a : Type) | mk; attempt Eq (UnitP A) x y where x : UnitP A, y : UnitP B."""
    b = ExportBuilder()
    p = b.emit_eq_and_nat()
    u_n = b.name_str(0, "u")
    lu = b.level_param(u_n)
    su = b.sort(lu)
    up_n = b.name_str(0, "UnitP")
    mk_n = b.name_str(up_n, "mk")
    rec_n = b.name_str(up_n, "rec")
    na, nm, nmk, nt = b.name_str(0, "a"), b.name_str(0, "motive"), b.name_str(0, "mk"), b.name_str(0, "t")
    upc, mkc = b.cnst(up_n), b.cnst(mk_n)
    up_ty = b.forall_e(na, p.type0, p.type0)
    mk_ty = b.forall_e(na, p.type0, b.app(upc, b.bvar(0)))
    mot_ty = b.forall_e(nt, b.app(upc, b.bvar(0)), su)
    min_ty = b.app(b.bvar(0), b.app(mkc, b.bvar(1)))
    rec_ty = b.forall_e(na, p.type0, b.forall_e(nm, mot_ty, b.forall_e(nmk, min_ty, b.forall_e(nt, b.app(upc, b.bvar(2)), b.app(b.bvar(2), b.bvar(0))))))
    rhs = b.lam(na, p.type0, b.lam(nm, mot_ty, b.lam(nmk, min_ty, b.bvar(0))))
    b.add_inductive(
        types=[{"name": up_n, "levelParams": [], "type": up_ty, "numParams": 1, "numIndices": 0, "all": [up_n], "ctors": [mk_n], "numNested": 0, "isRec": False, "isUnsafe": False, "isReflexive": False}],
        ctors=[{"name": mk_n, "levelParams": [], "type": mk_ty, "induct": up_n, "cidx": 0, "numParams": 1, "numFields": 0, "isUnsafe": False}],
        recs=[{"name": rec_n, "levelParams": [u_n], "type": rec_ty, "all": [up_n], "numParams": 1, "numIndices": 0, "numMotives": 1, "numMinors": 1, "rules": [{"ctor": mk_n, "nfields": 0, "rhs": rhs}], "k": False, "isUnsafe": False}],
    )
    a_n, b_n, x_n, y_n = b.name_str(0, "A"), b.name_str(0, "B"), b.name_str(0, "ux"), b.name_str(0, "uy")
    b.add_axiom(a_n, [], p.type0)
    b.add_axiom(b_n, [], p.type0)
    ua, ub = b.app(upc, b.cnst(a_n)), b.app(upc, b.cnst(b_n))
    b.add_axiom(x_n, [], ua)
    b.add_axiom(y_n, [], ub)
    eq1 = b.cnst(p.eq_n, [p.l1])
    refl1 = b.cnst(p.eq_refl_n, [p.l1])
    # If unit_like forgets to check def_eq(type_of(x), type_of(y)), UnitP A == UnitP B!
    b.add_thm(b.name_str(0, "bad_unit_param_eta"), [], b.apps(eq1, [ua, b.cnst(x_n), b.cnst(y_n)]), b.apps(refl1, [ua, b.cnst(x_n)]))
    return b.finish()


def hc_08_eta_lam_behind_let_ok() -> str:
    """Function eta (fun x => f x =?= f) where f's function type sits behind a let + MData."""
    b = ExportBuilder()
    p = b.emit_eq_and_nat()
    a_n, f_n = b.name_str(0, "A"), b.name_str(0, "f")
    b.add_axiom(a_n, [], p.type0)
    ac = b.cnst(a_n)
    nx, nt = b.name_str(0, "x"), b.name_str(0, "T")
    arr = b.forall_e(nx, ac, ac)
    f_ty = b.let_e(nt, p.type0, ac, b.mdata(b.forall_e(nx, b.bvar(0), b.bvar(1))))
    b.add_axiom(f_n, [], f_ty)
    fc = b.cnst(f_n)
    eta_f = b.lam(nx, ac, b.app(fc, b.bvar(0)))
    eq1 = b.cnst(p.eq_n, [p.l1])
    refl1 = b.cnst(p.eq_refl_n, [p.l1])
    b.add_thm(b.name_str(0, "eta_lam_let_ok"), [], b.apps(eq1, [arr, eta_f, fc]), b.apps(refl1, [arr, fc]))
    return b.finish()


CANDIDATES: List[Tuple[str, str, Callable[[], str]]] = [
    ("hc_01_quot_ind_overapplied_bad", "reject", hc_01_quot_ind_overapplied_bad),
    ("hc_02_mutual_rec_rule_proof_irrel_bad", "reject", hc_02_mutual_rec_rule_proof_irrel_bad),
    ("hc_03_open_subst_under_lam_let_ok", "accept", lambda: _hc_open_subst_under_lam_let(False)),
    ("hc_04_open_subst_under_lam_let_bad", "reject", lambda: _hc_open_subst_under_lam_let(True)),
    ("hc_05_proj_of_let_mdata_ctor_ok", "accept", hc_05_proj_of_let_mdata_ctor_ok),
    ("hc_06_imax_not_comm_bad", "reject", hc_06_imax_not_comm_bad),
    ("hc_07_unit_like_eta_param_mismatch_bad", "reject", hc_07_unit_like_eta_param_mismatch_bad),
    ("hc_08_eta_lam_behind_let_ok", "accept", hc_08_eta_lam_behind_let_ok),
]


def main() -> int:
    ap = argparse.ArgumentParser(description="Empirical Arena miner & 3-metric adversarial hill-climb runner")
    ap.add_argument("--mine-arena", action="store_true", help="Fetch and mine live + archived Arena results.json")
    ap.add_argument("--checker", action="append", default=[], help="Checker as name=/path/to/bin")
    ap.add_argument("--include-bundled-oracles", action="store_true", help="Also run con-leche, con-ron, nanoda")
    ap.add_argument("--timeout", type=float, default=10.0)
    ap.add_argument("--json-out", type=str, default="")
    args = ap.parse_args()

    arena_data = mine_arena() if args.mine_arena else {}

    oracles: List[OracleSpec] = []
    for item in args.checker:
        name, cmd = item.split("=", 1)
        oracles.append(OracleSpec(name=name, kind="cli", cmd=cmd.split(), verified=False))
    if args.include_bundled_oracles:
        oracles.extend(discover_oracles())

    if not oracles:
        print("No checkers specified; pass --checker name=path and/or --include-bundled-oracles")
        return 1

    print(f"\n=== Hill-Climb Candidate Evaluation ({len(CANDIDATES)} candidates x {len(oracles)} checkers) ===")
    print(f"{'Candidate':42s} | {'Exp':6s} | {'SoundKills':10s} | {'CompKills':9s} | {'Crash':5s} | Verdict & Details")
    print("-" * 115)

    rows = []
    with tempfile.TemporaryDirectory(prefix="l4kc_hc_") as td:
        td_p = pathlib.Path(td)
        for cid, exp, fn in CANDIDATES:
            p = td_p / f"{cid}.ndjson"
            p.write_text(fn(), encoding="utf-8")
            s_kills, c_kills, crashes, declines = [], [], [], []
            per_checker = {}
            for o in oracles:
                res = run_oracle(o, p, timeout_s=args.timeout)
                per_checker[o.name] = {"verdict": res.verdict, "rc": res.exit_code, "stderr": res.stderr[:120]}
                if res.is_hard_failure:
                    crashes.append(o.name)
                elif res.verdict == "decline":
                    declines.append(o.name)
                elif exp == "reject" and res.verdict == "accept":
                    s_kills.append(o.name)
                elif exp == "accept" and res.verdict == "reject":
                    c_kills.append(o.name)
            promote = "PROMOTE" if (s_kills or crashes) else ("KEEP_CANDIDATE" if c_kills else "CLEAN_PASS")
            detail = []
            if s_kills:
                detail.append(f"FA={s_kills}")
            if c_kills:
                detail.append(f"FR={c_kills}")
            if crashes:
                detail.append(f"CRASH={crashes}")
            if declines:
                detail.append(f"dec={len(declines)}")
            print(f"{cid:42s} | {exp:6s} | {len(s_kills):10d} | {len(c_kills):9d} | {len(crashes):5d} | {promote} {' '.join(detail)}")
            rows.append({
                "id": cid, "expected": exp,
                "soundness_kills": s_kills, "completeness_kills": c_kills,
                "crashes": crashes, "declines": declines,
                "verdict": promote, "per_checker": per_checker,
            })

    if args.json_out:
        pathlib.Path(args.json_out).write_text(json.dumps({"arena": arena_data, "candidates": rows}, indent=2))
        print(f"\nSaved hill-climb results to {args.json_out}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
