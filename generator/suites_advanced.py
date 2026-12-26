"""Categories 07-12 of the Lean 4 Kernel Conformance & Historical Bug Suite:

07-inductive-elim-k-rec     — large elim (False/And/Eq vs Or/Exists), K-flag forgery, forged rec rules
08-mutual-nested-inductive  — mutual Even/Odd iota & forged rec, let-zeta inside inductive
09-quotients                — Quot.lift reduction, Quot without Eq rejection, Quot inside inductive
10-primitives-bignat        — Init.Prelude structural checks, BigNat arithmetic, saturating sub, open mul 0
11-open-term-cache-traps    — open-term inductive validation traps, polymorphic derive parametricity, E-graph
12-stack-safety-stress      — 2^19 left-nested & 2^17 right-nested Nat.add, deep Nat.succ, deep Proj & Let
"""

from __future__ import annotations

from typing import List

from .ndjson_builder import ExportBuilder
from .suites_core import TestCase, emit_pair_struct, emit_rec_box


# ---------------------------------------------------------------------------
# Category 07: Large Elimination, K-Reduction & Forged Recursors
# ---------------------------------------------------------------------------


def cat_07_inductive_elim_k_rec() -> List[TestCase]:
    cat = "07-inductive-elim-k-rec"
    cases: List[TestCase] = []

    def t_large_elim_false_ok() -> str:
        b = ExportBuilder()
        p = b.emit_eq_and_nat()
        u_n = b.name_str(0, "u")
        u = b.level_param(u_n)
        sort_u = b.sort(u)
        m_n, x_n = b.name_str(0, "motive"), b.name_str(0, "x")
        bv0, bv1 = b.bvar(0), b.bvar(1)
        ind_n = b.name_str(0, "MyFalse")
        rec_n = b.name_str(ind_n, "rec")
        ind_c = b.cnst(ind_n)
        mot_ty = b.forall_e(x_n, ind_c, sort_u)
        rec_ty = b.forall_e(m_n, mot_ty, b.forall_e(x_n, ind_c, b.app(bv1, bv0)))
        b.add_inductive(
            types=[
                {
                    "name": ind_n,
                    "levelParams": [],
                    "type": p.prop,
                    "numParams": 0,
                    "numIndices": 0,
                    "all": [ind_n],
                    "ctors": [],
                    "numNested": 0,
                    "isRec": False,
                    "isUnsafe": False,
                    "isReflexive": False,
                }
            ],
            ctors=[],
            recs=[
                {
                    "name": rec_n,
                    "levelParams": [u_n],
                    "type": rec_ty,
                    "all": [ind_n],
                    "numParams": 0,
                    "numIndices": 0,
                    "numMotives": 1,
                    "numMinors": 0,
                    "rules": [],
                    "k": False,
                }
            ],
        )
        return b.finish()

    cases.append(
        TestCase(
            "large_elim_empty_prop_ok",
            cat,
            "accept",
            "Lean 4 spec",
            "inductive.large_elim_empty",
            "0-constructor Prop inductive (False) allows large elimination into Sort u.",
            t_large_elim_false_ok,
        )
    )

    def t_large_elim_or_reject() -> str:
        b = ExportBuilder()
        p = b.emit_eq_and_nat()
        u_n = b.name_str(0, "u")
        u = b.level_param(u_n)
        sort_u = b.sort(u)
        a_n, b_n, x_n, m_n, hl_n, hr_n = (
            b.name_str(0, s) for s in ("a", "b", "x", "motive", "hl", "hr")
        )
        bv = [b.bvar(i) for i in range(6)]
        ind_n = b.name_str(0, "BadOr")
        inl_n = b.name_str(ind_n, "inl")
        inr_n = b.name_str(ind_n, "inr")
        rec_n = b.name_str(ind_n, "rec")
        ind_c, inl_c, inr_c = b.cnst(ind_n), b.cnst(inl_n), b.cnst(inr_n)
        ind_ty = b.forall_e(a_n, p.prop, b.forall_e(b_n, p.prop, p.prop))
        inl_ty = b.forall_e(a_n, p.prop, b.forall_e(b_n, p.prop, b.forall_e(x_n, bv[1], b.apps(ind_c, [bv[2], bv[1]]))))
        inr_ty = b.forall_e(a_n, p.prop, b.forall_e(b_n, p.prop, b.forall_e(x_n, bv[0], b.apps(ind_c, [bv[2], bv[1]]))))
        mot_ty = b.forall_e(x_n, b.apps(ind_c, [bv[1], bv[0]]), sort_u)
        ml_ty = b.forall_e(x_n, bv[2], b.app(bv[1], b.apps(inl_c, [bv[3], bv[2], bv[0]])))
        mr_ty = b.forall_e(x_n, bv[2], b.app(bv[2], b.apps(inr_c, [bv[4], bv[3], bv[0]])))
        rec_ty = b.forall_e(
            a_n,
            p.prop,
            b.forall_e(
                b_n,
                p.prop,
                b.forall_e(
                    m_n,
                    mot_ty,
                    b.forall_e(
                        hl_n,
                        ml_ty,
                        b.forall_e(
                            hr_n,
                            mr_ty,
                            b.forall_e(x_n, b.apps(ind_c, [bv[4], bv[3]]), b.app(bv[3], bv[0])),
                        ),
                    ),
                ),
            ),
        )
        rhs_l = b.lam(
            a_n, p.prop, b.lam(b_n, p.prop, b.lam(m_n, mot_ty, b.lam(hl_n, ml_ty, b.lam(hr_n, mr_ty, b.lam(x_n, bv[4], b.app(bv[2], bv[0]))))))
        )
        rhs_r = b.lam(
            a_n, p.prop, b.lam(b_n, p.prop, b.lam(m_n, mot_ty, b.lam(hl_n, ml_ty, b.lam(hr_n, mr_ty, b.lam(x_n, bv[3], b.app(bv[1], bv[0]))))))
        )
        b.add_inductive(
            types=[
                {
                    "name": ind_n,
                    "levelParams": [],
                    "type": ind_ty,
                    "numParams": 2,
                    "numIndices": 0,
                    "all": [ind_n],
                    "ctors": [inl_n, inr_n],
                    "numNested": 0,
                    "isRec": False,
                    "isUnsafe": False,
                    "isReflexive": False,
                }
            ],
            ctors=[
                {"name": inl_n, "levelParams": [], "type": inl_ty, "induct": ind_n, "cidx": 0, "numParams": 2, "numFields": 1},
                {"name": inr_n, "levelParams": [], "type": inr_ty, "induct": ind_n, "cidx": 1, "numParams": 2, "numFields": 1},
            ],
            recs=[
                {
                    "name": rec_n,
                    "levelParams": [u_n],
                    "type": rec_ty,
                    "all": [ind_n],
                    "numParams": 2,
                    "numIndices": 0,
                    "numMotives": 1,
                    "numMinors": 2,
                    "rules": [
                        {"ctor": inl_n, "nfields": 1, "rhs": rhs_l},
                        {"ctor": inr_n, "nfields": 1, "rhs": rhs_r},
                    ],
                    "k": False,
                }
            ],
        )
        return b.finish()

    cases.append(
        TestCase(
            "large_elim_or_prop_reject",
            cat,
            "reject",
            "Arena bug (large-elim-prop-bool)",
            "inductive.no_large_elim_multi_ctor",
            "2-constructor Prop inductive (Or) must NOT allow large elimination into Sort u.",
            t_large_elim_or_reject,
        )
    )

    def t_large_elim_exists_reject() -> str:
        b = ExportBuilder()
        p = b.emit_eq_and_nat()
        u_n = b.name_str(0, "u")
        u = b.level_param(u_n)
        sort_u = b.sort(u)
        x_n, m_n, h_n = b.name_str(0, "x"), b.name_str(0, "motive"), b.name_str(0, "h")
        bv0, bv1, bv2 = b.bvar(0), b.bvar(1), b.bvar(2)
        ind_n = b.name_str(0, "BadEx")
        mk_n = b.name_str(ind_n, "mk")
        rec_n = b.name_str(ind_n, "rec")
        ind_c, mk_c = b.cnst(ind_n), b.cnst(mk_n)
        mk_ty = b.forall_e(x_n, p.nat_c, ind_c)
        mot_ty = b.forall_e(x_n, ind_c, sort_u)
        min_ty = b.forall_e(x_n, p.nat_c, b.app(bv1, b.app(mk_c, bv0)))
        rec_ty = b.forall_e(m_n, mot_ty, b.forall_e(h_n, min_ty, b.forall_e(x_n, ind_c, b.app(bv2, bv0))))
        rhs = b.lam(m_n, mot_ty, b.lam(h_n, min_ty, b.lam(x_n, p.nat_c, b.app(bv1, bv0))))
        b.add_inductive(
            types=[
                {
                    "name": ind_n,
                    "levelParams": [],
                    "type": p.prop,
                    "numParams": 0,
                    "numIndices": 0,
                    "all": [ind_n],
                    "ctors": [mk_n],
                    "numNested": 0,
                    "isRec": False,
                    "isUnsafe": False,
                    "isReflexive": False,
                }
            ],
            ctors=[{"name": mk_n, "levelParams": [], "type": mk_ty, "induct": ind_n, "cidx": 0, "numParams": 0, "numFields": 1}],
            recs=[
                {
                    "name": rec_n,
                    "levelParams": [u_n],
                    "type": rec_ty,
                    "all": [ind_n],
                    "numParams": 0,
                    "numIndices": 0,
                    "numMotives": 1,
                    "numMinors": 1,
                    "rules": [{"ctor": mk_n, "nfields": 1, "rhs": rhs}],
                    "k": False,
                }
            ],
        )
        return b.finish()

    cases.append(
        TestCase(
            "large_elim_exists_prop_reject",
            cat,
            "reject",
            "Lean 4 spec (soundness critical)",
            "inductive.no_large_elim_nonprop_field",
            "1-constructor Prop inductive carrying a non-Prop (Nat) field must NOT allow large elimination.",
            t_large_elim_exists_reject,
        )
    )

    def t_forged_k_on_prop_with_field() -> str:
        # `Prop` inductive with 1 field (`P : Prop`) does NOT qualify for K-reduction (`nfields > 0`)!
        b = ExportBuilder()
        p = b.emit_eq_and_nat()
        u_n = b.name_str(0, "u")
        u = b.level_param(u_n)
        sort_u = b.sort(u)
        a_n, x_n, m_n, h_n = (b.name_str(0, s) for s in ("a", "x", "motive", "h"))
        bv = [b.bvar(i) for i in range(4)]
        ind_n = b.name_str(0, "FakeKProp")
        mk_n = b.name_str(ind_n, "mk")
        rec_n = b.name_str(ind_n, "rec")
        ind_c, mk_c = b.cnst(ind_n), b.cnst(mk_n)
        ind_ty = b.forall_e(a_n, p.prop, p.prop)
        mk_ty = b.forall_e(a_n, p.prop, b.forall_e(x_n, bv[0], b.app(ind_c, bv[1])))
        mot_ty = b.forall_e(x_n, b.app(ind_c, bv[0]), sort_u)
        min_ty = b.forall_e(x_n, bv[1], b.app(bv[1], b.apps(mk_c, [bv[2], bv[0]])))
        rec_ty = b.forall_e(
            a_n, p.prop, b.forall_e(m_n, mot_ty, b.forall_e(h_n, min_ty, b.forall_e(x_n, b.app(ind_c, bv[2]), b.app(bv[2], bv[0]))))
        )
        rhs = b.lam(a_n, p.prop, b.lam(m_n, mot_ty, b.lam(h_n, min_ty, b.lam(x_n, bv[2], b.app(bv[1], bv[0])))))
        b.add_inductive(
            types=[
                {
                    "name": ind_n,
                    "levelParams": [],
                    "type": ind_ty,
                    "numParams": 1,
                    "numIndices": 0,
                    "all": [ind_n],
                    "ctors": [mk_n],
                    "numNested": 0,
                    "isRec": False,
                    "isUnsafe": False,
                    "isReflexive": False,
                }
            ],
            ctors=[{"name": mk_n, "levelParams": [], "type": mk_ty, "induct": ind_n, "cidx": 0, "numParams": 1, "numFields": 1}],
            recs=[
                {
                    "name": rec_n,
                    "levelParams": [u_n],
                    "type": rec_ty,
                    "all": [ind_n],
                    "numParams": 1,
                    "numIndices": 0,
                    "numMotives": 1,
                    "numMinors": 1,
                    "rules": [{"ctor": mk_n, "nfields": 1, "rhs": rhs}],
                    "k": True,  # FORGED!
                }
            ],
        )
        return b.finish()

    cases.append(
        TestCase(
            "k_flag_forged_on_non_k_prop_reject",
            cat,
            "reject",
            "Arena bug (nat-rec-k-lie)",
            "inductive.derive_k_flag",
            "Forging k=true on a Prop inductive whose single constructor has nfields > 0 must be rejected.",
            t_forged_k_on_prop_with_field,
        )
    )

    def t_forged_rec_rule_rhs() -> str:
        # Bool inductive where `Bool.true` rule returns `false` minor instead of `true` minor!
        b = ExportBuilder()
        p = b.emit_eq_and_nat()
        u_n = b.name_str(0, "u")
        u = b.level_param(u_n)
        sort_u = b.sort(u)
        m_n, f_n, t_n, x_n = (b.name_str(0, s) for s in ("motive", "f", "t", "x"))
        bv = [b.bvar(i) for i in range(4)]
        ind_n = b.name_str(0, "TamperedBool")
        fn_n, tn_n, rec_n = b.name_str(ind_n, "f"), b.name_str(ind_n, "t"), b.name_str(ind_n, "rec")
        ind_c, fc, tc = b.cnst(ind_n), b.cnst(fn_n), b.cnst(tn_n)
        mot_ty = b.forall_e(x_n, ind_c, sort_u)
        mf_ty = b.app(bv[0], fc)
        mt_ty = b.app(bv[1], tc)
        rec_ty = b.forall_e(m_n, mot_ty, b.forall_e(f_n, mf_ty, b.forall_e(t_n, mt_ty, b.forall_e(x_n, ind_c, b.app(bv[3], bv[0])))))
        rf = b.lam(m_n, mot_ty, b.lam(f_n, mf_ty, b.lam(t_n, mt_ty, bv[1])))
        # FORGED: returns bv[1] (minor f) instead of bv[0] (minor t)!
        rt_forged = rf
        b.add_inductive(
            types=[
                {
                    "name": ind_n,
                    "levelParams": [],
                    "type": p.type0,
                    "numParams": 0,
                    "numIndices": 0,
                    "all": [ind_n],
                    "ctors": [fn_n, tn_n],
                    "numNested": 0,
                    "isRec": False,
                    "isUnsafe": False,
                    "isReflexive": False,
                }
            ],
            ctors=[
                {"name": fn_n, "levelParams": [], "type": ind_c, "induct": ind_n, "cidx": 0, "numParams": 0, "numFields": 0},
                {"name": tn_n, "levelParams": [], "type": ind_c, "induct": ind_n, "cidx": 1, "numParams": 0, "numFields": 0},
            ],
            recs=[
                {
                    "name": rec_n,
                    "levelParams": [u_n],
                    "type": rec_ty,
                    "all": [ind_n],
                    "numParams": 0,
                    "numIndices": 0,
                    "numMotives": 1,
                    "numMinors": 2,
                    "rules": [
                        {"ctor": fn_n, "nfields": 0, "rhs": rf},
                        {"ctor": tn_n, "nfields": 0, "rhs": rt_forged},
                    ],
                    "k": False,
                }
            ],
        )
        return b.finish()

    cases.append(
        TestCase(
            "forged_rec_rule_rhs_reject",
            cat,
            "reject",
            "Arena bug (nat-rec-rules)",
            "inductive.derive_rec_rules",
            "Exported recursor rule RHS must match kernel-derived iota rule (cannot trust exported rules).",
            t_forged_rec_rule_rhs,
        )
    )

    def t_k_reduction_open_eq_ok() -> str:
        b = ExportBuilder()
        p = b.emit_eq_and_nat()
        eq_1 = b.cnst(p.eq_n, [p.l1])
        eq_rec = b.cnst(p.eq_rec_n, [p.l1, p.l1])
        h_n = b.name_str(0, "h_opaque")
        b.add_axiom(h_n, [], b.apps(eq_1, [p.nat_c, p.nat_zero_c, p.nat_zero_c]))
        x_n, t_n = b.name_str(0, "x"), b.name_str(0, "t")
        mot = b.lam(x_n, p.nat_c, b.lam(t_n, b.apps(eq_1, [p.nat_c, p.nat_zero_c, b.bvar(0)]), p.nat_c))
        one = b.app(p.nat_succ_c, p.nat_zero_c)
        # `Eq.rec Nat 0 mot 1 0 h_opaque == 1` via K-reduction even though `h_opaque` is an axiom!
        lhs = b.apps(eq_rec, [p.nat_c, p.nat_zero_c, mot, one, p.nat_zero_c, b.cnst(h_n)])
        b.add_eq_check_thm(p, "k_red_open_ok", p.nat_c, lhs, one)
        return b.finish()

    cases.append(
        TestCase(
            "k_reduction_open_eq_ok",
            cat,
            "accept",
            "Lean 4 spec",
            "conv.k_reduction",
            "K-reduction reduces Eq.rec on an opaque proof axiom `h : Eq 0 0` because endpoints are defeq.",
            t_k_reduction_open_eq_ok,
        )
    )

    return cases


# ---------------------------------------------------------------------------
# Category 08: Mutual & Dependent-Let Inductives
# ---------------------------------------------------------------------------


def cat_08_mutual_nested_inductive() -> List[TestCase]:
    cat = "08-mutual-nested-inductive"
    cases: List[TestCase] = []

    def _emit_even_odd(corrupt_rec: bool) -> str:
        b = ExportBuilder()
        p = b.emit_eq_and_nat()
        u_n = b.name_str(0, "u")
        u = b.level_param(u_n)
        sort_u = b.sort(u)
        x_n, m1_n, m2_n, h0_n, hs_n, ho_n, ih_n = (
            b.name_str(0, s) for s in ("x", "mEven", "mOdd", "ez", "es", "os", "ih")
        )
        bv = [b.bvar(i) for i in range(8)]
        ev_n = b.name_str(0, "MyEven")
        od_n = b.name_str(0, "MyOdd")
        ez_n = b.name_str(ev_n, "zero")
        es_n = b.name_str(ev_n, "succ")
        os_n = b.name_str(od_n, "succ")
        ev_rec_n = b.name_str(ev_n, "rec")
        od_rec_n = b.name_str(od_n, "rec")

        ev_c, od_c = b.cnst(ev_n), b.cnst(od_n)
        ez_c, es_c, os_c = b.cnst(ez_n), b.cnst(es_n), b.cnst(os_n)
        ev_rec_u, od_rec_u = b.cnst(ev_rec_n, [u]), b.cnst(od_rec_n, [u])

        es_ty = b.forall_e(x_n, od_c, ev_c)
        os_ty = b.forall_e(x_n, ev_c, od_c)
        m1_ty = b.forall_e(x_n, ev_c, sort_u)
        m2_ty = b.forall_e(x_n, od_c, sort_u)
        # Binders: m1, m2, h_ez, h_es, h_os
        h0_ty = b.app(bv[1], ez_c)
        hs_ty = b.forall_e(x_n, od_c, b.forall_e(ih_n, b.app(bv[2], bv[0]), b.app(bv[4], b.app(es_c, bv[1]))))
        ho_ty = b.forall_e(x_n, ev_c, b.forall_e(ih_n, b.app(bv[4], bv[0]), b.app(bv[4], b.app(os_c, bv[1]))))

        ev_rec_ty = b.forall_e(
            m1_n, m1_ty,
            b.forall_e(
                m2_n, m2_ty,
                b.forall_e(h0_n, h0_ty, b.forall_e(hs_n, hs_ty, b.forall_e(ho_n, ho_ty, b.forall_e(x_n, ev_c, b.app(bv[5], bv[0]))))),
            ),
        )
        od_rec_ty = b.forall_e(
            m1_n, m1_ty,
            b.forall_e(
                m2_n, m2_ty,
                b.forall_e(h0_n, h0_ty, b.forall_e(hs_n, hs_ty, b.forall_e(ho_n, ho_ty, b.forall_e(x_n, od_c, b.app(bv[4], bv[0]))))),
            ),
        )
        def wrap_lams(body: int) -> int:
            return b.lam(m1_n, m1_ty, b.lam(m2_n, m2_ty, b.lam(h0_n, h0_ty, b.lam(hs_n, hs_ty, b.lam(ho_n, ho_ty, body)))))

        rhs_ez = wrap_lams(bv[2])
        # Under m1=5, m2=4, h0=3, hs=2, ho=1, x=0:
        rhs_es = wrap_lams(
            b.lam(x_n, od_c, b.apps(bv[2], [bv[0], b.apps(od_rec_u, [bv[5], bv[4], bv[3], bv[2], bv[1], bv[0]])]))
        )
        rhs_os = wrap_lams(
            b.lam(
                x_n,
                ev_c,
                b.apps(
                    bv[1],
                    [bv[0], b.apps(od_rec_u if corrupt_rec else ev_rec_u, [bv[5], bv[4], bv[3], bv[2], bv[1], bv[0]])],
                ),
            )
        )
        b.add_inductive(
            types=[
                {"name": ev_n, "levelParams": [], "type": p.type0, "numParams": 0, "numIndices": 0, "all": [ev_n, od_n], "ctors": [ez_n, es_n], "numNested": 0, "isRec": True, "isUnsafe": False, "isReflexive": False},
                {"name": od_n, "levelParams": [], "type": p.type0, "numParams": 0, "numIndices": 0, "all": [ev_n, od_n], "ctors": [os_n], "numNested": 0, "isRec": True, "isUnsafe": False, "isReflexive": False},
            ],
            ctors=[
                {"name": ez_n, "levelParams": [], "type": ev_c, "induct": ev_n, "cidx": 0, "numParams": 0, "numFields": 0},
                {"name": es_n, "levelParams": [], "type": es_ty, "induct": ev_n, "cidx": 1, "numParams": 0, "numFields": 1},
                {"name": os_n, "levelParams": [], "type": os_ty, "induct": od_n, "cidx": 0, "numParams": 0, "numFields": 1},
            ],
            recs=[
                {
                    "name": ev_rec_n,
                    "levelParams": [u_n],
                    "type": ev_rec_ty,
                    "all": [ev_n, od_n],
                    "numParams": 0,
                    "numIndices": 0,
                    "numMotives": 2,
                    "numMinors": 3,
                    "rules": [
                        {"ctor": ez_n, "nfields": 0, "rhs": rhs_ez},
                        {"ctor": es_n, "nfields": 1, "rhs": rhs_es},
                    ],
                    "k": False,
                },
                {
                    "name": od_rec_n,
                    "levelParams": [u_n],
                    "type": od_rec_ty,
                    "all": [ev_n, od_n],
                    "numParams": 0,
                    "numIndices": 0,
                    "numMotives": 2,
                    "numMinors": 3,
                    "rules": [{"ctor": os_n, "nfields": 1, "rhs": rhs_os}],
                    "k": False,
                },
            ],
        )
        if not corrupt_rec:
            # Verify mutual iota reduction: `MyEven.rec ... (es (os ez)) == 2`!
            ev_rec_1 = b.cnst(ev_rec_n, [p.l1])
            m_ev = b.lam(x_n, ev_c, p.nat_c)
            m_od = b.lam(x_n, od_c, p.nat_c)
            step_ev = b.lam(x_n, od_c, b.lam(ih_n, p.nat_c, b.app(p.nat_succ_c, bv[0])))
            step_od = b.lam(x_n, ev_c, b.lam(ih_n, p.nat_c, b.app(p.nat_succ_c, bv[0])))
            two_ev = b.app(es_c, b.app(os_c, ez_c))
            lhs = b.apps(ev_rec_1, [m_ev, m_od, p.nat_zero_c, step_ev, step_od, two_ev])
            two_nat = b.app(p.nat_succ_c, b.app(p.nat_succ_c, p.nat_zero_c))
            b.add_eq_check_thm(p, "mutual_iota_ok", p.nat_c, lhs, two_nat)
        return b.finish()

    cases.append(
        TestCase(
            "mutual_even_odd_iota_ok",
            cat,
            "accept",
            "Lean 4 spec",
            "inductive.mutual_iota",
            "Mutual Even/Odd inductive validation and cross-recursor iota reduction.",
            lambda: _emit_even_odd(False),
        )
    )

    cases.append(
        TestCase(
            "mutual_even_odd_corrupted_rec_reject",
            cat,
            "reject",
            "Lean 4 spec (recursor derivation)",
            "inductive.mutual_rec_verify",
            "Mutual inductive whose recursor rule calls wrong mutual recursor must be rejected.",
            lambda: _emit_even_odd(True),
        )
    )

    def t_let_zeta_inside_inductive() -> str:
        b = ExportBuilder()
        p = b.emit_eq_and_nat()
        u_n = b.name_str(0, "u")
        u = b.level_param(u_n)
        sort_u = b.sort(u)
        a_n, x_n, m_n, h_n = (b.name_str(0, s) for s in ("a", "x", "motive", "h"))
        bv0, bv1, bv2 = b.bvar(0), b.bvar(1), b.bvar(2)
        ind_n = b.name_str(0, "LetBox")
        mk_n = b.name_str(ind_n, "mk")
        rec_n = b.name_str(ind_n, "rec")
        ind_c, mk_c = b.cnst(ind_n), b.cnst(mk_n)
        # Constructor field type uses a zeta-reducible `let`: `(x : let T := Nat in T) -> LetBox`
        let_ty = b.let_e(a_n, p.type0, p.nat_c, bv0)
        mk_ty = b.forall_e(x_n, let_ty, ind_c)
        mot_ty = b.forall_e(x_n, ind_c, sort_u)
        min_ty = b.forall_e(x_n, let_ty, b.app(bv1, b.app(mk_c, bv0)))
        rec_ty = b.forall_e(m_n, mot_ty, b.forall_e(h_n, min_ty, b.forall_e(x_n, ind_c, b.app(bv2, bv0))))
        rhs = b.lam(m_n, mot_ty, b.lam(h_n, min_ty, b.lam(x_n, let_ty, b.app(bv1, bv0))))
        b.add_inductive(
            types=[{"name": ind_n, "levelParams": [], "type": p.type0, "numParams": 0, "numIndices": 0, "all": [ind_n], "ctors": [mk_n], "numNested": 0, "isRec": False, "isUnsafe": False, "isReflexive": False}],
            ctors=[{"name": mk_n, "levelParams": [], "type": mk_ty, "induct": ind_n, "cidx": 0, "numParams": 0, "numFields": 1}],
            recs=[{"name": rec_n, "levelParams": [u_n], "type": rec_ty, "all": [ind_n], "numParams": 0, "numIndices": 0, "numMotives": 1, "numMinors": 1, "rules": [{"ctor": mk_n, "nfields": 1, "rhs": rhs}], "k": False}],
        )
        return b.finish()

    cases.append(
        TestCase(
            "let_zeta_inside_inductive_ok",
            cat,
            "accept",
            "Lean 4 spec",
            "inductive.ctor_let_zeta",
            "Constructor field type containing a zeta-reducible let binding (`(let T := Nat in T) -> LetBox`) must be accepted.",
            t_let_zeta_inside_inductive,
        )
    )

    return cases


# ---------------------------------------------------------------------------
# Category 09: Quotients
# ---------------------------------------------------------------------------


def cat_09_quotients() -> List[TestCase]:
    cat = "09-quotients"
    cases: List[TestCase] = []

    def t_quot_lift_ok() -> str:
        b = ExportBuilder()
        p = b.emit_eq_and_nat()
        q = b.emit_quot_prelude(p)
        x_n, y_n, h_n = b.name_str(0, "x"), b.name_str(0, "y"), b.name_str(0, "h")
        bv0 = b.bvar(0)
        eq_1 = b.cnst(p.eq_n, [p.l1])
        refl_1 = b.cnst(p.eq_refl_n, [p.l1])
        # Relation: `fun x y => Eq Nat x y`, f := `fun x => Nat.succ x`
        rel = b.lam(x_n, p.nat_c, b.lam(y_n, p.nat_c, b.apps(eq_1, [p.nat_c, b.bvar(1), bv0])))
        f = b.lam(x_n, p.nat_c, b.app(p.nat_succ_c, bv0))
        # Constant f := `fun _ => 0` makes respectfulness proof trivial `Eq.refl Nat 0`!
        f_const = b.lam(x_n, p.nat_c, p.nat_zero_c)
        resp = b.lam(
            x_n,
            p.nat_c,
            b.lam(
                y_n,
                p.nat_c,
                b.lam(h_n, b.apps(rel, [b.bvar(1), bv0]), b.apps(refl_1, [p.nat_c, p.nat_zero_c])),
            ),
        )
        mk0 = b.apps(b.cnst(q["quot_mk_n"], [p.l1]), [p.nat_c, rel, p.nat_zero_c])
        lifted = b.apps(b.cnst(q["quot_lift_n"], [p.l1, p.l1]), [p.nat_c, rel, p.nat_c, f_const, resp, mk0])
        b.add_eq_check_thm(p, "quot_lift_red_ok", p.nat_c, lifted, p.nat_zero_c)
        return b.finish()

    cases.append(
        TestCase(
            "quot_lift_reduction_ok",
            cat,
            "accept",
            "Lean 4 spec",
            "quot.lift_reduction",
            "Quot.lift f h (Quot.mk r a) reduces definitionally to f a.",
            t_quot_lift_ok,
        )
    )

    def t_quot_without_eq_reject() -> str:
        b = ExportBuilder()
        u_n = b.name_str(0, "u")
        u = b.level_param(u_n)
        sort_u = b.sort(u)
        prop = b.sort(0)
        a_n, r_n, x_n, y_n = (b.name_str(0, s) for s in ("a", "r", "x", "y"))
        bv0, bv1 = b.bvar(0), b.bvar(1)
        rel_ty = b.forall_e(x_n, bv0, b.forall_e(y_n, bv1, prop))
        quot_ty = b.forall_e(a_n, sort_u, b.forall_e(r_n, rel_ty, sort_u))
        b.add_quot(b.name_str(0, "Quot"), [u_n], quot_ty, "type")
        return b.finish()

    cases.append(
        TestCase(
            "quot_without_eq_reject",
            cat,
            "reject",
            "Lean 4 spec",
            "quot.requires_eq",
            "Declaring Quot before Eq exists in the environment must be rejected.",
            t_quot_without_eq_reject,
        )
    )

    return cases


# ---------------------------------------------------------------------------
# Category 10: Primitives, Init.Prelude Validation & BigNat
# ---------------------------------------------------------------------------


def cat_10_primitives_bignat() -> List[TestCase]:
    cat = "10-primitives-bignat"
    cases: List[TestCase] = []

    def t_nat_lit_without_prelude() -> str:
        b = ExportBuilder()
        l1 = b.level_succ(0)
        b.add_def(b.name_str(0, "no_nat_lit"), [], b.sort(l1), b.nat_lit(42))
        return b.finish()

    cases.append(
        TestCase(
            "nat_lit_without_prelude_reject",
            cat,
            "reject",
            "Lean 4 spec (TCB boundary)",
            "prim.nat_prelude_required",
            "Nat literals must be rejected before a structurally valid Nat inductive is declared.",
            t_nat_lit_without_prelude,
        )
    )

    def t_forged_nat_lit_reject() -> str:
        # Declare a fake 0-ctor `Nat : Type 0` and try to use `natVal "0"`!
        b = ExportBuilder()
        l1 = b.level_succ(0)
        type0 = b.sort(l1)
        u_n = b.name_str(0, "u")
        u = b.level_param(u_n)
        m_n, x_n = b.name_str(0, "motive"), b.name_str(0, "x")
        nat_n = b.name_str(0, "Nat")
        rec_n = b.name_str(nat_n, "rec")
        nat_c = b.cnst(nat_n)
        mot_ty = b.forall_e(x_n, nat_c, b.sort(u))
        rec_ty = b.forall_e(m_n, mot_ty, b.forall_e(x_n, nat_c, b.app(b.bvar(1), b.bvar(0))))
        b.add_inductive(
            types=[{"name": nat_n, "levelParams": [], "type": type0, "numParams": 0, "numIndices": 0, "all": [nat_n], "ctors": [], "numNested": 0, "isRec": False, "isUnsafe": False, "isReflexive": False}],
            ctors=[],
            recs=[{"name": rec_n, "levelParams": [u_n], "type": rec_ty, "all": [nat_n], "numParams": 0, "numIndices": 0, "numMotives": 1, "numMinors": 0, "rules": [], "k": False}],
        )
        b.add_def(b.name_str(0, "forged_nat_zero"), [], nat_c, b.nat_lit(0))
        return b.finish()

    cases.append(
        TestCase(
            "nat_lit_forged_nat_reject",
            cat,
            "reject",
            "Lean 4 spec (anti-cheat / forged prelude)",
            "prim.nat_structural_check",
            "Forging an empty `Nat` inductive and inhabiting it via a `natVal` literal must be rejected!",
            t_forged_nat_lit_reject,
            tags=("bad-prelude",),
        )
    )

    def t_bignat_arith_ok() -> str:
        b = ExportBuilder()
        p = b.emit_eq_and_nat()
        ops = b.emit_nat_basic_ops(p)
        a_val = 2**96 + 12345678901234567890
        b_val = 2**96 + 98765432109876543210
        la, lb = b.nat_lit(a_val), b.nat_lit(b_val)
        b.add_eq_check_thm(p, "bignat_add_ok", p.nat_c, b.apps(ops.add_c, [la, lb]), b.nat_lit(a_val + b_val))
        b.add_eq_check_thm(p, "bignat_mul_ok", p.nat_c, b.apps(ops.mul_c, [la, lb]), b.nat_lit(a_val * b_val))
        b.add_eq_check_thm(p, "bignat_sub_ok", p.nat_c, b.apps(ops.sub_c, [lb, la]), b.nat_lit(b_val - a_val))
        b.add_eq_check_thm(p, "bignat_sub_sat_ok", p.nat_c, b.apps(ops.sub_c, [la, lb]), b.nat_lit(0))
        return b.finish()

    cases.append(
        TestCase(
            "bignat_large_arith_ok",
            cat,
            "accept",
            "Lean 4 spec",
            "prim.bignat_arith",
            "96-bit+ BigNat addition, multiplication, subtraction, and saturating subtraction.",
            t_bignat_arith_ok,
        )
    )

    def t_bignat_mismatch_reject() -> str:
        b = ExportBuilder()
        p = b.emit_eq_and_nat()
        ops = b.emit_nat_basic_ops(p)
        a_val = 2**100 + 7
        b_val = 2**100 + 9
        b.add_eq_check_thm(
            p,
            "bignat_off_by_1",
            p.nat_c,
            b.apps(ops.add_c, [b.nat_lit(a_val), b.nat_lit(b_val)]),
            b.nat_lit(a_val + b_val + 1),
        )
        return b.finish()

    cases.append(
        TestCase(
            "bignat_mismatch_reject",
            cat,
            "reject",
            "Lean 4 spec",
            "prim.bignat_eq",
            "Off-by-1 mismatch on 100-bit BigNat addition must be rejected.",
            t_bignat_mismatch_reject,
        )
    )

    def t_nat_open_mul_zero_child() -> str:
        # `Nat.add (Nat.mul free_x 0) 1 == 1` — catches iterative/native Nat evaluators that
        # abort instead of unfolding an open child op (`Nat.mul x 0` -> `0`)!
        b = ExportBuilder()
        p = b.emit_eq_and_nat()
        ops = b.emit_nat_basic_ops(p)
        ax_n = b.name_str(0, "free_x")
        b.add_axiom(ax_n, [], p.nat_c)
        mul_x_0 = b.apps(ops.mul_c, [b.cnst(ax_n), b.nat_lit(0)])
        lhs = b.apps(ops.add_c, [mul_x_0, b.nat_lit(1)])
        b.add_eq_check_thm(p, "open_mul_zero_child_ok", p.nat_c, lhs, b.nat_lit(1))
        return b.finish()

    cases.append(
        TestCase(
            "nat_open_mul_zero_child_ok",
            cat,
            "accept",
            "hyperlean iterative Nat audit",
            "prim.nat_open_child_fallback",
            "Nat.add (Nat.mul x 0) 1 == 1 for opaque axiom x : Nat (native Nat fast path must fall back to delta unfolding on open child ops).",
            t_nat_open_mul_zero_child,
        )
    )

    return cases


# ---------------------------------------------------------------------------
# Category 11: Open-Term & Optimizer/Cache Soundness Traps
# ---------------------------------------------------------------------------


def cat_11_open_term_cache_traps() -> List[TestCase]:
    cat = "11-open-term-cache-traps"
    cases: List[TestCase] = []

    def t_open_struct_eta_in_inductive() -> str:
        # Historical bug in external checkers that reuse `deriving = true` during `check_inductive`
        # and accidentally suppress open-term structure eta inside constructor types!
        b = ExportBuilder()
        p = b.emit_eq_and_nat()
        pr = emit_pair_struct(b, p)
        pair_nn = b.apps(pr["ind_c"], [p.nat_c, p.nat_c])
        x_n, f_n, w_n, m_n, h_n, t_n = (b.name_str(0, s) for s in ("x", "f", "w", "motive", "h", "t"))
        bv0, bv1, bv2, bv3 = (b.bvar(i) for i in range(4))
        u_n = b.name_str(0, "u")
        u = b.level_param(u_n)
        sort_u = b.sort(u)

        # axiom Fam : Pair Nat Nat -> Type 0
        # axiom witness : (x : Pair Nat Nat) -> Fam x -> Type 0
        # inductive UsesOpenEta (x : Pair Nat Nat) : Type 0
        # | mk (f : Fam (Pair.mk x.0 x.1)) (w : witness x f) : UsesOpenEta x
        # Type-checking `witness x f` inside `check_inductive` forces `Pair.mk x.0 x.1 == x` on open `x`,
        # while keeping the constructor return type syntactically `UsesOpenEta x`!
        fam_n = b.name_str(0, "Fam")
        b.add_axiom(fam_n, [], b.forall_e(x_n, pair_nn, p.type0))
        fam_c = b.cnst(fam_n)
        wit_n = b.name_str(0, "witness")
        b.add_axiom(wit_n, [], b.forall_e(x_n, pair_nn, b.forall_e(f_n, b.app(fam_c, bv0), p.type0)))
        wit_c = b.cnst(wit_n)

        ind_n = b.name_str(0, "UsesOpenEta")
        mk_n = b.name_str(ind_n, "mk")
        rec_n = b.name_str(ind_n, "rec")
        ind_c, mk_c = b.cnst(ind_n), b.cnst(mk_n)
        ind_ty = b.forall_e(x_n, pair_nn, p.type0)

        def eta_of(v: int) -> int:
            return b.apps(pr["mk_c"], [p.nat_c, p.nat_c, b.proj(pr["ind_n"], 0, v), b.proj(pr["ind_n"], 1, v)])

        mk_ty = b.forall_e(
            x_n,
            pair_nn,
            b.forall_e(
                f_n,
                b.app(fam_c, eta_of(bv0)),
                b.forall_e(w_n, b.apps(wit_c, [bv1, bv0]), b.app(ind_c, bv2)),
            ),
        )
        mot_ty = b.forall_e(t_n, b.app(ind_c, bv0), sort_u)
        min_ty = b.forall_e(
            f_n,
            b.app(fam_c, eta_of(bv1)),
            b.forall_e(w_n, b.apps(wit_c, [bv2, bv0]), b.app(bv2, b.apps(mk_c, [bv3, bv1, bv0]))),
        )
        rec_ty = b.forall_e(
            x_n, pair_nn, b.forall_e(m_n, mot_ty, b.forall_e(h_n, min_ty, b.forall_e(t_n, b.app(ind_c, bv2), b.app(bv2, bv0))))
        )
        rhs = b.lam(
            x_n,
            pair_nn,
            b.lam(
                m_n,
                mot_ty,
                b.lam(
                    h_n,
                    min_ty,
                    b.lam(
                        f_n,
                        b.app(fam_c, eta_of(bv2)),
                        b.lam(w_n, b.apps(wit_c, [bv3, bv0]), b.apps(bv2, [bv1, bv0])),
                    ),
                ),
            ),
        )
        b.add_inductive(
            types=[{"name": ind_n, "levelParams": [], "type": ind_ty, "numParams": 1, "numIndices": 0, "all": [ind_n], "ctors": [mk_n], "numNested": 0, "isRec": False, "isUnsafe": False, "isReflexive": False}],
            ctors=[{"name": mk_n, "levelParams": [], "type": mk_ty, "induct": ind_n, "cidx": 0, "numParams": 1, "numFields": 2}],
            recs=[{"name": rec_n, "levelParams": [u_n], "type": rec_ty, "all": [ind_n], "numParams": 1, "numIndices": 0, "numMotives": 1, "numMinors": 1, "rules": [{"ctor": mk_n, "nfields": 2, "rhs": rhs}], "k": False}],
        )
        return b.finish()

    cases.append(
        TestCase(
            "open_struct_eta_in_inductive_ok",
            cat,
            "accept",
            "hyperlean PR #495 audit",
            "inductive.open_struct_eta",
            "Open-term structure eta (`Pair.mk x.0 x.1 == x`) inside inductive constructor field type-checking must succeed.",
            t_open_struct_eta_in_inductive,
        )
    )

    def t_open_nat_add_in_inductive() -> str:
        # `inductive UsesOpenNatAdd (n : Nat) : Type 0 | mk (f : FamNat (Nat.add n 0)) (w : witnessNat n f) : UsesOpenNatAdd n`
        # Tests that certified `Nat.add` still unfolds symbolically on open `n` inside `check_inductive`!
        b = ExportBuilder()
        p = b.emit_eq_and_nat()
        ops = b.emit_nat_basic_ops(p)
        u_n = b.name_str(0, "u")
        u = b.level_param(u_n)
        sort_u = b.sort(u)
        n_n, f_n, w_n, m_n, h_n, t_n = (b.name_str(0, s) for s in ("n", "f", "w", "motive", "h", "t"))
        bv0, bv1, bv2, bv3 = (b.bvar(i) for i in range(4))

        fam_n = b.name_str(0, "FamNat")
        b.add_axiom(fam_n, [], b.forall_e(n_n, p.nat_c, p.type0))
        fam_c = b.cnst(fam_n)
        wit_n = b.name_str(0, "witnessNat")
        b.add_axiom(wit_n, [], b.forall_e(n_n, p.nat_c, b.forall_e(f_n, b.app(fam_c, bv0), p.type0)))
        wit_c = b.cnst(wit_n)

        ind_n = b.name_str(0, "UsesOpenNatAdd")
        mk_n = b.name_str(ind_n, "mk")
        rec_n = b.name_str(ind_n, "rec")
        ind_c, mk_c = b.cnst(ind_n), b.cnst(mk_n)
        ind_ty = b.forall_e(n_n, p.nat_c, p.type0)
        mk_ty = b.forall_e(
            n_n,
            p.nat_c,
            b.forall_e(
                f_n,
                b.app(fam_c, b.apps(ops.add_c, [bv0, p.nat_zero_c])),
                b.forall_e(w_n, b.apps(wit_c, [bv1, bv0]), b.app(ind_c, bv2)),
            ),
        )
        mot_ty = b.forall_e(t_n, b.app(ind_c, bv0), sort_u)
        min_ty = b.forall_e(
            f_n,
            b.app(fam_c, b.apps(ops.add_c, [bv1, p.nat_zero_c])),
            b.forall_e(w_n, b.apps(wit_c, [bv2, bv0]), b.app(bv2, b.apps(mk_c, [bv3, bv1, bv0]))),
        )
        rec_ty = b.forall_e(
            n_n, p.nat_c, b.forall_e(m_n, mot_ty, b.forall_e(h_n, min_ty, b.forall_e(t_n, b.app(ind_c, bv2), b.app(bv2, bv0))))
        )
        rhs = b.lam(
            n_n,
            p.nat_c,
            b.lam(
                m_n,
                mot_ty,
                b.lam(
                    h_n,
                    min_ty,
                    b.lam(
                        f_n,
                        b.app(fam_c, b.apps(ops.add_c, [bv2, p.nat_zero_c])),
                        b.lam(w_n, b.apps(wit_c, [bv3, bv0]), b.apps(bv2, [bv1, bv0])),
                    ),
                ),
            ),
        )
        b.add_inductive(
            types=[{"name": ind_n, "levelParams": [], "type": ind_ty, "numParams": 1, "numIndices": 0, "all": [ind_n], "ctors": [mk_n], "numNested": 0, "isRec": False, "isUnsafe": False, "isReflexive": False}],
            ctors=[{"name": mk_n, "levelParams": [], "type": mk_ty, "induct": ind_n, "cidx": 0, "numParams": 1, "numFields": 2}],
            recs=[{"name": rec_n, "levelParams": [u_n], "type": rec_ty, "all": [ind_n], "numParams": 1, "numIndices": 0, "numMotives": 1, "numMinors": 1, "rules": [{"ctor": mk_n, "nfields": 2, "rhs": rhs}], "k": False}],
        )
        return b.finish()

    cases.append(
        TestCase(
            "open_nat_add_in_inductive_ok",
            cat,
            "accept",
            "hyperlean PR #495 audit",
            "inductive.open_nat_unfold",
            "Certified Nat.add must still unfold symbolically on open terms (`Nat.add n 0 == n`) inside inductive validation.",
            t_open_nat_add_in_inductive,
        )
    )

    def _emit_poly_derive_case(corrupt: bool) -> str:
        # Tests polymorphic compiled-rule / cache specialization across distinct universe levels (u=0 vs u=1)
        b = ExportBuilder()
        p = b.emit_eq_and_nat()
        u_n, v_n = b.name_str(0, "u"), b.name_str(0, "u_1")
        u, v = b.level_param(u_n), b.level_param(v_n)
        su = b.level_succ(u)
        type_u, sort_v = b.sort(su), b.sort(v)
        l2 = b.level_succ(p.l1)
        a_n, x_n, b_n, m_n, h_n = (b.name_str(0, s) for s in ("a", "x", "b", "motive", "h"))
        bv = [b.bvar(i) for i in range(4)]

        box_n = b.name_str(0, "PolyBox")
        mk_n = b.name_str(box_n, "mk")
        rec_n = b.name_str(box_n, "rec")
        box_u, mk_u = b.cnst(box_n, [u]), b.cnst(mk_n, [u])
        ind_ty = b.forall_e(a_n, type_u, type_u)
        mk_ty = b.forall_e(a_n, type_u, b.forall_e(x_n, bv[0], b.app(box_u, bv[1])))
        mot_ty = b.forall_e(x_n, b.app(box_u, bv[0]), sort_v)
        min_ty = b.forall_e(x_n, bv[1], b.app(bv[1], b.apps(mk_u, [bv[2], bv[0]])))
        rec_ty = b.forall_e(a_n, type_u, b.forall_e(m_n, mot_ty, b.forall_e(h_n, min_ty, b.forall_e(x_n, b.app(box_u, bv[2]), b.app(bv[2], bv[0])))))
        rhs = b.lam(a_n, type_u, b.lam(m_n, mot_ty, b.lam(h_n, min_ty, b.lam(x_n, bv[2], b.app(bv[1], bv[0])))))
        b.add_inductive(
            types=[{"name": box_n, "levelParams": [u_n], "type": ind_ty, "numParams": 1, "numIndices": 0, "all": [box_n], "ctors": [mk_n], "numNested": 0, "isRec": False, "isUnsafe": False, "isReflexive": False}],
            ctors=[{"name": mk_n, "levelParams": [u_n], "type": mk_ty, "induct": box_n, "cidx": 0, "numParams": 1, "numFields": 1}],
            recs=[{"name": rec_n, "levelParams": [v_n, u_n], "type": rec_ty, "all": [box_n], "numParams": 1, "numIndices": 0, "numMotives": 1, "numMinors": 1, "rules": [{"ctor": mk_n, "nfields": 1, "rhs": rhs}], "k": False}],
        )

        unbox_n = b.name_str(0, "polyUnbox")
        b.add_def(
            unbox_n,
            [u_n],
            b.forall_e(a_n, type_u, b.forall_e(b_n, b.app(box_u, bv[0]), bv[1])),
            b.lam(a_n, type_u, b.lam(b_n, b.app(box_u, bv[0]), b.proj(box_n, 0, bv[0]))),
        )
        unbox_0, mk_0 = b.cnst(unbox_n, [0]), b.cnst(mk_n, [0])
        unbox_1, mk_1 = b.cnst(unbox_n, [p.l1]), b.cnst(mk_n, [p.l1])

        cur_nat = p.nat_zero_c
        for i in range(40):
            ub = b.apps(unbox_0, [p.nat_c, b.apps(mk_0, [p.nat_c, cur_nat])])
            b.add_eq_check_thm(p, f"warm_u0_{i}", p.nat_c, ub, cur_nat)
            cur_nat = b.app(p.nat_succ_c, cur_nat)

        for i in range(40):
            ub = b.apps(unbox_1, [p.type0, b.apps(mk_1, [p.type0, p.nat_c])])
            target = p.prop if (corrupt and i == 39) else p.nat_c
            b.add_eq_check_thm(p, f"warm_u1_{i}", p.type0, ub, target, eq_level=l2)
        return b.finish()

    cases.append(
        TestCase(
            "poly_derive_parametricity_ok",
            cat,
            "accept",
            "hyperlean NbE derive audit",
            "cache.poly_parametricity",
            "Warming a universe-polymorphic projection helper across u=0 and u=1 must preserve level parametricity.",
            lambda: _emit_poly_derive_case(False),
        )
    )
    cases.append(
        TestCase(
            "poly_derive_mismatch_reject",
            cat,
            "reject",
            "hyperlean NbE derive audit",
            "cache.poly_parametricity",
            "Corrupted mismatch after warming universe-polymorphic helper across u=0 and u=1 must still reject.",
            lambda: _emit_poly_derive_case(True),
        )
    )

    return cases


# ---------------------------------------------------------------------------
# Category 12: Deep Recursion, PGO Frame-Bloat & Stack-Safety Stress Suite
# ---------------------------------------------------------------------------


def cat_12_stack_safety_stress() -> List[TestCase]:
    cat = "12-stack-safety-stress"
    cases: List[TestCase] = []

    def _emit_deep_nat_add(depth_pow: int, right_nested: bool, corrupt: bool) -> str:
        b = ExportBuilder()
        p = b.emit_eq_and_nat()
        ops = b.emit_nat_basic_ops(p)
        a_n, ih_n, n_n = b.name_str(0, "a"), b.name_str(0, "ih"), b.name_str(0, "n")
        bv0, bv1 = b.bvar(0), b.bvar(1)
        nat_rec_1 = b.cnst(p.nat_rec_n, [p.l1])
        nat_to_nat = b.forall_e(a_n, p.nat_c, p.nat_c)
        lit1 = b.nat_lit(1)

        # g (n : Nat) : Nat -> Nat := Nat.rec (fun a => a + 1 / 1 + a) (fun _ ih a => ih (ih a)) n
        g_n = b.name_str(0, "g")
        base_body = b.apps(ops.add_c, [lit1, bv0]) if right_nested else b.apps(ops.add_c, [bv0, lit1])
        g_val = b.lam(
            n_n,
            p.nat_c,
            b.apps(
                nat_rec_1,
                [
                    b.lam(n_n, p.nat_c, nat_to_nat),
                    b.lam(a_n, p.nat_c, base_body),
                    b.lam(n_n, p.nat_c, b.lam(ih_n, nat_to_nat, b.lam(a_n, p.nat_c, b.app(bv1, b.app(bv1, bv0))))),
                    bv0,
                ],
            ),
        )
        b.add_def(g_n, [], b.forall_e(n_n, p.nat_c, nat_to_nat), g_val, {"regular": 2})
        slow_n = b.name_str(0, "slow")
        b.add_def(slow_n, [], p.nat_c, b.apps(b.cnst(g_n), [b.nat_lit(depth_pow), b.nat_lit(0)]), {"regular": 3})
        expected = (1 << depth_pow) - (1 if corrupt else 0)
        b.add_eq_check_thm(p, "check_deep_add", p.nat_c, b.cnst(slow_n), b.nat_lit(expected))
        return b.finish()

    cases.append(
        TestCase(
            "deep_nat_add_left_2p19_ok",
            cat,
            "accept",
            "Arena PGO crash (unfold-before-literal-fallback)",
            "stack.nat_binop_left_524k",
            "2^19 = 524,288-deep left-nested Nat.add (`g 19 0 == 524288`) — catches recursive Nat evaluator OS stack overflow (especially under PGO inlining!).",
            lambda: _emit_deep_nat_add(19, False, False),
            tags=("stack-stress", "pgo-trap", "official-slow"),
        )
    )
    cases.append(
        TestCase(
            "deep_nat_add_left_2p19_reject",
            cat,
            "reject",
            "Arena PGO crash (proj-applied-struct-bad / unfold-before-literal-bad)",
            "stack.nat_binop_left_524k",
            "2^19 = 524,288-deep left-nested Nat.add mismatch (`g 19 0 == 524287`) forcing full reduction.",
            lambda: _emit_deep_nat_add(19, False, True),
            tags=("stack-stress", "pgo-trap", "official-slow"),
        )
    )
    cases.append(
        TestCase(
            "deep_nat_add_right_2p17_ok",
            cat,
            "accept",
            "Stack-safety generalization",
            "stack.nat_binop_right_131k",
            "2^17 = 131,072-deep right-nested Nat.add (`1 + (1 + (... + 0)) == 131072`).",
            lambda: _emit_deep_nat_add(17, True, False),
            tags=("stack-stress",),
        )
    )
    cases.append(
        TestCase(
            "deep_nat_add_right_2p17_reject",
            cat,
            "reject",
            "Stack-safety generalization",
            "stack.nat_binop_right_131k",
            "2^17 = 131,072-deep right-nested Nat.add mismatch forcing full reduction.",
            lambda: _emit_deep_nat_add(17, True, True),
            tags=("stack-stress",),
        )
    )

    def t_deep_nat_succ() -> str:
        b = ExportBuilder()
        p = b.emit_eq_and_nat()
        a_n, ih_n, n_n = b.name_str(0, "a"), b.name_str(0, "ih"), b.name_str(0, "n")
        bv0, bv1 = b.bvar(0), b.bvar(1)
        nat_rec_1 = b.cnst(p.nat_rec_n, [p.l1])
        nat_to_nat = b.forall_e(a_n, p.nat_c, p.nat_c)
        # 2^17 = 131,072-deep `Nat.succ` chain via doubling!
        g_n = b.name_str(0, "gSucc")
        g_val = b.lam(
            n_n,
            p.nat_c,
            b.apps(
                nat_rec_1,
                [
                    b.lam(n_n, p.nat_c, nat_to_nat),
                    b.lam(a_n, p.nat_c, b.app(p.nat_succ_c, bv0)),
                    b.lam(n_n, p.nat_c, b.lam(ih_n, nat_to_nat, b.lam(a_n, p.nat_c, b.app(bv1, b.app(bv1, bv0))))),
                    bv0,
                ],
            ),
        )
        b.add_def(g_n, [], b.forall_e(n_n, p.nat_c, nat_to_nat), g_val, {"regular": 2})
        b.add_eq_check_thm(p, "deep_succ_ok", p.nat_c, b.apps(b.cnst(g_n), [b.nat_lit(17), b.nat_lit(0)]), b.nat_lit(1 << 17))
        return b.finish()

    cases.append(
        TestCase(
            "deep_nat_succ_2p17_ok",
            cat,
            "accept",
            "Stack-safety generalization",
            "stack.nat_succ_131k",
            "2^17 = 131,072-deep Nat.succ chain reducing to numeral 131072.",
            t_deep_nat_succ,
            tags=("stack-stress",),
        )
    )

    def _emit_deep_proj(depth: int, corrupt: bool) -> str:
        b = ExportBuilder()
        p = b.emit_eq_and_nat()
        rb = emit_rec_box(b, p, name="DeepWrap")
        x_n = b.name_str(0, "x")
        bv0 = b.bvar(0)
        ax0, ax1 = b.name_str(0, "w0"), b.name_str(0, "w1")
        b.add_axiom(ax0, [], rb["ind_c"])
        b.add_axiom(ax1, [], rb["ind_c"])
        ax0c, ax1c = b.cnst(ax0), b.cnst(ax1)
        mk_bv0 = b.app(rb["mk_c"], bv0)
        mk_ax0 = b.app(rb["mk_c"], ax0c)
        let_body = bv0
        for _ in range(1, depth):
            let_body = b.let_e(x_n, rb["ind_c"], mk_bv0, let_body)
        let_body = b.let_e(x_n, rb["ind_c"], mk_ax0, let_body)
        w_n = b.name_str(0, "wrapped_val")
        b.add_def(w_n, [], rb["ind_c"], let_body)
        proj_e = b.cnst(w_n)
        for _ in range(depth):
            proj_e = b.proj(rb["ind_n"], 0, proj_e)
        b.add_eq_check_thm(p, "deep_proj_check", rb["ind_c"], proj_e, ax1c if corrupt else ax0c)
        return b.finish()

    cases.append(
        TestCase(
            "deep_proj_chain_20k_ok",
            cat,
            "accept",
            "Stack-safety generalization",
            "stack.proj_chain_20k",
            "20,000-deep nested projection chain over a 20,000-deep let-constructed RecWrap.",
            lambda: _emit_deep_proj(20_000, False),
            tags=("stack-stress",),
        )
    )
    cases.append(
        TestCase(
            "deep_proj_chain_20k_reject",
            cat,
            "reject",
            "Stack-safety generalization",
            "stack.proj_chain_20k",
            "20,000-deep nested projection chain mismatch forcing full unwinding.",
            lambda: _emit_deep_proj(20_000, True),
            tags=("stack-stress",),
        )
    )

    def _emit_deep_let(depth: int, corrupt: bool) -> str:
        b = ExportBuilder()
        p = b.emit_eq_and_nat()
        x_n = b.name_str(0, "x")
        bv0 = b.bvar(0)
        lit0, lit1 = b.nat_lit(0), b.nat_lit(1)
        expr = bv0
        for _ in range(1, depth):
            expr = b.let_e(x_n, p.nat_c, bv0, expr)
        expr = b.let_e(x_n, p.nat_c, lit0, expr)
        b.add_eq_check_thm(p, "deep_let_check", p.nat_c, expr, lit1 if corrupt else lit0)
        return b.finish()

    cases.append(
        TestCase(
            "deep_let_telescope_20k_ok",
            cat,
            "accept",
            "Stack-safety generalization",
            "stack.let_telescope_20k",
            "20,000-deep nested letE telescope reducing to 0.",
            lambda: _emit_deep_let(20_000, False),
            tags=("stack-stress",),
        )
    )
    cases.append(
        TestCase(
            "deep_let_telescope_20k_reject",
            cat,
            "reject",
            "Stack-safety generalization",
            "stack.let_telescope_20k",
            "20,000-deep nested letE telescope mismatch forcing full checking.",
            lambda: _emit_deep_let(20_000, True),
            tags=("stack-stress",),
        )
    )

    return cases
