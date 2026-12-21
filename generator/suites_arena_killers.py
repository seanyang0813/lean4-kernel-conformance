"""Categories 17-18 of the Lean 4 Kernel Conformance & Arena-Killer Suite:

17-recursor-and-inductive-forgery — Arena's #1 soundness killers (rec-rule/rec-type proof-irrel forgery,
    inductive-undeclared-universe, inductive-split-all, unit-rec-rule, rec motive univ collision,
    indexed 1-ctor Proj, struct-eta param mismatch, non-uniform mutual blocks, ctor return/param forgery)
18-bad-prelude-and-literals       — Forged String/Bool/Nat preludes, strVal without String,
    ill-typed let inside declaration type, Nat.rec directly on literals, Nat op zero/2^64 edges
"""

from __future__ import annotations

from typing import List

from .ndjson_builder import ExportBuilder
from .suites_core import TestCase


def _emit_true(b: ExportBuilder, p) -> tuple[int, int, int]:
    """Emit canonical `True : Prop | intro : True`."""
    u_n = b.name_str(0, "u")
    lu = b.level_param(u_n)
    su = b.sort(lu)
    t_n = b.name_str(0, "True")
    intro_n = b.name_str(t_n, "intro")
    rec_n = b.name_str(t_n, "rec")
    tc = b.cnst(t_n)
    ic = b.cnst(intro_n)
    nm, nintro, nt = b.name_str(0, "motive"), b.name_str(0, "intro"), b.name_str(0, "t")
    motive_ty = b.forall_e(nt, tc, su)
    minor_ty = b.app(b.bvar(0), ic)
    rec_ty = b.forall_e(
        nm, motive_ty, b.forall_e(nintro, minor_ty, b.forall_e(nt, tc, b.app(b.bvar(2), b.bvar(0))))
    )
    rhs = b.lam(nm, motive_ty, b.lam(nintro, minor_ty, b.bvar(0)))
    b.add_inductive(
        types=[
            {
                "name": t_n,
                "levelParams": [],
                "type": p.prop,
                "numParams": 0,
                "numIndices": 0,
                "all": [t_n],
                "ctors": [intro_n],
                "numNested": 0,
                "isRec": False,
                "isUnsafe": False,
                "isReflexive": False,
            }
        ],
        ctors=[
            {
                "name": intro_n,
                "levelParams": [],
                "type": tc,
                "induct": t_n,
                "cidx": 0,
                "numParams": 0,
                "numFields": 0,
                "isUnsafe": False,
            }
        ],
        recs=[
            {
                "name": rec_n,
                "levelParams": [u_n],
                "type": rec_ty,
                "all": [t_n],
                "numParams": 0,
                "numIndices": 0,
                "numMotives": 1,
                "numMinors": 1,
                "rules": [{"ctor": intro_n, "nfields": 0, "rhs": rhs}],
                "k": True,
                "isUnsafe": False,
            }
        ],
    )
    return t_n, intro_n, tc


# ===========================================================================
# Category 17: Recursor & Inductive Forgery (Top Arena Soundness Killers)
# ===========================================================================


def cat_17_recursor_and_inductive_forgery() -> List[TestCase]:
    cat = "17-recursor-and-inductive-forgery"
    out: List[TestCase] = []

    # 17.1 & 17.2: rec-rule-proof-irrel & rec-type-proof-irrel (#1 Arena killer!)
    def _rec_proof_irrel(forge_type: bool) -> str:
        b = ExportBuilder()
        p = b.emit_eq_and_nat()
        _, intro_n, true_c = _emit_true(b, p)
        intro_c = b.cnst(intro_n)
        u_n = b.name_str(0, "u")
        lu = b.level_param(u_n)
        su = b.sort(lu)

        pb_n = b.name_str(0, "PBox")
        mk_n = b.name_str(pb_n, "mk")
        rec_n = b.name_str(pb_n, "rec")
        pbc = b.cnst(pb_n)
        mkc = b.cnst(mk_n)
        nh, nm, nmk, nt = (
            b.name_str(0, "h"),
            b.name_str(0, "motive"),
            b.name_str(0, "mk"),
            b.name_str(0, "t"),
        )
        mk_ty = b.forall_e(nh, true_c, pbc)
        motive_ty = b.forall_e(nt, pbc, su)
        # Canonical minor: ∀ h : True, motive (PBox.mk h)
        # Forged minor:    ∀ h : True, motive (PBox.mk True.intro)  (defeq by proof-irrel, NOT structurally eq!)
        minor_arg = b.app(mkc, intro_c) if forge_type else b.app(mkc, b.bvar(0))
        minor_ty = b.forall_e(nh, true_c, b.app(b.bvar(1), minor_arg))
        rec_ty = b.forall_e(
            nm, motive_ty, b.forall_e(nmk, minor_ty, b.forall_e(nt, pbc, b.app(b.bvar(2), b.bvar(0))))
        )
        # Canonical rhs: fun motive minor h => minor h
        # Forged rhs:    fun motive minor h => minor True.intro  (defeq by proof-irrel, NOT structurally eq!)
        rhs_arg = intro_c if not forge_type else b.bvar(0)
        rhs = b.lam(nm, motive_ty, b.lam(nmk, minor_ty, b.lam(nh, true_c, b.app(b.bvar(1), rhs_arg))))
        b.add_inductive(
            types=[
                {
                    "name": pb_n,
                    "levelParams": [],
                    "type": p.type0,
                    "numParams": 0,
                    "numIndices": 0,
                    "all": [pb_n],
                    "ctors": [mk_n],
                    "numNested": 0,
                    "isRec": False,
                    "isUnsafe": False,
                    "isReflexive": False,
                }
            ],
            ctors=[
                {
                    "name": mk_n,
                    "levelParams": [],
                    "type": mk_ty,
                    "induct": pb_n,
                    "cidx": 0,
                    "numParams": 0,
                    "numFields": 1,
                    "isUnsafe": False,
                }
            ],
            recs=[
                {
                    "name": rec_n,
                    "levelParams": [u_n],
                    "type": rec_ty,
                    "all": [pb_n],
                    "numParams": 0,
                    "numIndices": 0,
                    "numMotives": 1,
                    "numMinors": 1,
                    "rules": [{"ctor": mk_n, "nfields": 1, "rhs": rhs}],
                    "k": False,
                    "isUnsafe": False,
                }
            ],
        )
        return b.finish()

    out.append(
        TestCase(
            id="rec_rule_proof_irrel_reject",
            category=cat,
            expected="reject",
            origin="arena-2026-12/bugs/rec-rule-proof-irrel",
            spec_rule="Exported recursor rule RHS must match the kernel-generated RHS structurally, not merely up to proof-irrelevance def_eq",
            description="Forges PBox.rec rule RHS to `fun m minor h => minor True.intro` instead of `minor h`.",
            build=lambda: _rec_proof_irrel(False),
            tags=("recursor", "proof-irrel", "soundness", "arena-killer"),
        )
    )
    out.append(
        TestCase(
            id="rec_type_proof_irrel_reject",
            category=cat,
            expected="reject",
            origin="arena-2026-12/bugs/rec-type-proof-irrel",
            spec_rule="Exported recursor type must match the kernel-generated type structurally, not merely up to proof-irrelevance def_eq",
            description="Forges PBox.rec minor premise type to `∀ h : True, motive (PBox.mk True.intro)` instead of `motive (PBox.mk h)`.",
            build=lambda: _rec_proof_irrel(True),
            tags=("recursor", "proof-irrel", "soundness", "arena-killer"),
        )
    )

    # 17.3: inductive-undeclared-universe
    def _inductive_undeclared_universe() -> str:
        b = ExportBuilder()
        u_n = b.name_str(0, "u")
        lu = b.level_param(u_n)
        su = b.sort(lu)
        u1_n = b.name_str(0, "u_1")
        lu1 = b.level_param(u1_n)
        su1 = b.sort(lu1)
        bad_n = b.name_str(0, "BadU")
        mk_n = b.name_str(bad_n, "mk")
        rec_n = b.name_str(bad_n, "rec")
        bc = b.cnst(bad_n)
        mkc = b.cnst(mk_n)
        nm, nmk, nt = b.name_str(0, "motive"), b.name_str(0, "mk"), b.name_str(0, "t")
        motive_ty = b.forall_e(nt, bc, su1)
        minor_ty = b.app(b.bvar(0), mkc)
        rec_ty = b.forall_e(
            nm, motive_ty, b.forall_e(nmk, minor_ty, b.forall_e(nt, bc, b.app(b.bvar(2), b.bvar(0))))
        )
        rhs = b.lam(nm, motive_ty, b.lam(nmk, minor_ty, b.bvar(0)))
        b.add_inductive(
            types=[
                {
                    "name": bad_n,
                    "levelParams": [],  # Undeclared u in Sort u!
                    "type": su,
                    "numParams": 0,
                    "numIndices": 0,
                    "all": [bad_n],
                    "ctors": [mk_n],
                    "numNested": 0,
                    "isRec": False,
                    "isUnsafe": False,
                    "isReflexive": False,
                }
            ],
            ctors=[
                {
                    "name": mk_n,
                    "levelParams": [],
                    "type": bc,
                    "induct": bad_n,
                    "cidx": 0,
                    "numParams": 0,
                    "numFields": 0,
                    "isUnsafe": False,
                }
            ],
            recs=[
                {
                    "name": rec_n,
                    "levelParams": [u1_n],
                    "type": rec_ty,
                    "all": [bad_n],
                    "numParams": 0,
                    "numIndices": 0,
                    "numMotives": 1,
                    "numMinors": 1,
                    "rules": [{"ctor": mk_n, "nfields": 0, "rhs": rhs}],
                    "k": False,
                    "isUnsafe": False,
                }
            ],
        )
        return b.finish()

    out.append(
        TestCase(
            id="inductive_undeclared_universe_reject",
            category=cat,
            expected="reject",
            origin="arena-2026-12/other/inductive-undeclared-universe",
            spec_rule="Inductive type declarations must validate that all universe parameters in their types are declared in levelParams",
            description="Declares `inductive BadU : Sort u` with empty `levelParams: []`.",
            build=_inductive_undeclared_universe,
            tags=("inductive", "universe", "soundness", "arena-killer"),
        )
    )

    # 17.4: inductive-split-all
    def _inductive_split_all() -> str:
        b = ExportBuilder()
        l1 = b.level_succ(0)
        type0 = b.sort(l1)
        u_n = b.name_str(0, "u")
        lu = b.level_param(u_n)
        su = b.sort(lu)
        even_n = b.name_str(0, "SplitEven")
        odd_n = b.name_str(0, "SplitOdd")
        mk_n = b.name_str(even_n, "mk")
        rec_n = b.name_str(even_n, "rec")
        ec = b.cnst(even_n)
        mkc = b.cnst(mk_n)
        nm, nmk, nt = b.name_str(0, "motive"), b.name_str(0, "mk"), b.name_str(0, "t")
        motive_ty = b.forall_e(nt, ec, su)
        minor_ty = b.app(b.bvar(0), mkc)
        rec_ty = b.forall_e(
            nm, motive_ty, b.forall_e(nmk, minor_ty, b.forall_e(nt, ec, b.app(b.bvar(2), b.bvar(0))))
        )
        rhs = b.lam(nm, motive_ty, b.lam(nmk, minor_ty, b.bvar(0)))
        b.add_inductive(
            types=[
                {
                    "name": even_n,
                    "levelParams": [],
                    "type": type0,
                    "numParams": 0,
                    "numIndices": 0,
                    "all": [even_n, odd_n],  # Split mutual block: odd_n missing from types!
                    "ctors": [mk_n],
                    "numNested": 0,
                    "isRec": False,
                    "isUnsafe": False,
                    "isReflexive": False,
                }
            ],
            ctors=[
                {
                    "name": mk_n,
                    "levelParams": [],
                    "type": ec,
                    "induct": even_n,
                    "cidx": 0,
                    "numParams": 0,
                    "numFields": 0,
                    "isUnsafe": False,
                }
            ],
            recs=[
                {
                    "name": rec_n,
                    "levelParams": [u_n],
                    "type": rec_ty,
                    "all": [even_n, odd_n],
                    "numParams": 0,
                    "numIndices": 0,
                    "numMotives": 1,
                    "numMinors": 1,
                    "rules": [{"ctor": mk_n, "nfields": 0, "rhs": rhs}],
                    "k": False,
                    "isUnsafe": False,
                }
            ],
        )
        return b.finish()

    out.append(
        TestCase(
            id="inductive_split_all_reject",
            category=cat,
            expected="reject",
            origin="arena-2026-12/bugs/inductive-split-all",
            spec_rule="An inductive block's `all` list must match the exact set of types declared in that block",
            description="Declares SplitEven with `all: [SplitEven, SplitOdd]` while omitting SplitOdd from `types`.",
            build=_inductive_split_all,
            tags=("inductive", "mutual", "soundness", "arena-killer"),
        )
    )

    # 17.5: unit-rec-rule forged
    def _unit_rec_rule_forged() -> str:
        b = ExportBuilder()
        l1 = b.level_succ(0)
        type0 = b.sort(l1)
        u_n = b.name_str(0, "u")
        lu = b.level_param(u_n)
        su = b.sort(lu)
        un = b.name_str(0, "MyUnit")
        mk_n = b.name_str(un, "mk")
        rec_n = b.name_str(un, "rec")
        uc = b.cnst(un)
        mkc = b.cnst(mk_n)
        nm, nmk, nt = b.name_str(0, "motive"), b.name_str(0, "mk"), b.name_str(0, "t")
        motive_ty = b.forall_e(nt, uc, su)
        minor_ty = b.app(b.bvar(0), mkc)
        rec_ty = b.forall_e(
            nm, motive_ty, b.forall_e(nmk, minor_ty, b.forall_e(nt, uc, b.app(b.bvar(2), b.bvar(0))))
        )
        # Forged RHS: returns `motive MyUnit.mk` (the TYPE) instead of `minor` (bvar 0)!
        bad_rhs = b.lam(nm, motive_ty, b.lam(nmk, minor_ty, b.app(b.bvar(1), mkc)))
        b.add_inductive(
            types=[
                {
                    "name": un,
                    "levelParams": [],
                    "type": type0,
                    "numParams": 0,
                    "numIndices": 0,
                    "all": [un],
                    "ctors": [mk_n],
                    "numNested": 0,
                    "isRec": False,
                    "isUnsafe": False,
                    "isReflexive": False,
                }
            ],
            ctors=[
                {
                    "name": mk_n,
                    "levelParams": [],
                    "type": uc,
                    "induct": un,
                    "cidx": 0,
                    "numParams": 0,
                    "numFields": 0,
                    "isUnsafe": False,
                }
            ],
            recs=[
                {
                    "name": rec_n,
                    "levelParams": [u_n],
                    "type": rec_ty,
                    "all": [un],
                    "numParams": 0,
                    "numIndices": 0,
                    "numMotives": 1,
                    "numMinors": 1,
                    "rules": [{"ctor": mk_n, "nfields": 0, "rhs": bad_rhs}],
                    "k": False,
                    "isUnsafe": False,
                }
            ],
        )
        return b.finish()

    out.append(
        TestCase(
            id="unit_rec_rule_forged_reject",
            category=cat,
            expected="reject",
            origin="arena-2026-12/bugs/unit-rec-rule",
            spec_rule="Unit-like 0-field recursor rules must still be validated against the kernel-generated RHS",
            description="Forges MyUnit.rec rule RHS to return `motive MyUnit.mk` instead of the minor premise.",
            build=_unit_rec_rule_forged,
            tags=("recursor", "soundness", "arena-killer"),
        )
    )

    # 17.6: Recursor motive universe colliding with inductive's universe param
    def _rec_motive_univ_collision() -> str:
        b = ExportBuilder()
        u_n = b.name_str(0, "u")
        lu = b.level_param(u_n)
        su = b.sort(lu)
        pb_n = b.name_str(0, "PolyBox")
        mk_n = b.name_str(pb_n, "mk")
        rec_n = b.name_str(pb_n, "rec")
        na, nx, nm, nmk, nt = (
            b.name_str(0, "a"),
            b.name_str(0, "x"),
            b.name_str(0, "motive"),
            b.name_str(0, "mk"),
            b.name_str(0, "t"),
        )
        pbc = b.cnst(pb_n, [lu])
        mkc = b.cnst(mk_n, [lu])
        pb_ty = b.forall_e(na, su, su)
        mk_ty = b.forall_e(na, su, b.forall_e(nx, b.bvar(0), b.app(pbc, b.bvar(1))))
        motive_ty = b.forall_e(nt, b.app(pbc, b.bvar(0)), su)
        minor_ty = b.forall_e(nx, b.bvar(1), b.app(b.bvar(1), b.apps(mkc, [b.bvar(2), b.bvar(0)])))
        rec_ty = b.forall_e(
            na,
            su,
            b.forall_e(
                nm,
                motive_ty,
                b.forall_e(
                    nmk,
                    minor_ty,
                    b.forall_e(nt, b.app(pbc, b.bvar(2)), b.app(b.bvar(2), b.bvar(0))),
                ),
            ),
        )
        rhs = b.lam(
            na,
            su,
            b.lam(
                nm,
                motive_ty,
                b.lam(nmk, minor_ty, b.lam(nx, b.bvar(2), b.app(b.bvar(1), b.bvar(0)))),
            ),
        )
        b.add_inductive(
            types=[
                {
                    "name": pb_n,
                    "levelParams": [u_n],
                    "type": pb_ty,
                    "numParams": 1,
                    "numIndices": 0,
                    "all": [pb_n],
                    "ctors": [mk_n],
                    "numNested": 0,
                    "isRec": False,
                    "isUnsafe": False,
                    "isReflexive": False,
                }
            ],
            ctors=[
                {
                    "name": mk_n,
                    "levelParams": [u_n],
                    "type": mk_ty,
                    "induct": pb_n,
                    "cidx": 0,
                    "numParams": 1,
                    "numFields": 1,
                    "isUnsafe": False,
                }
            ],
            recs=[
                {
                    "name": rec_n,
                    "levelParams": [u_n, u_n],  # Duplicate/colliding motive universe param!
                    "type": rec_ty,
                    "all": [pb_n],
                    "numParams": 1,
                    "numIndices": 0,
                    "numMotives": 1,
                    "numMinors": 1,
                    "rules": [{"ctor": mk_n, "nfields": 1, "rhs": rhs}],
                    "k": False,
                    "isUnsafe": False,
                }
            ],
        )
        return b.finish()

    out.append(
        TestCase(
            id="rec_motive_univ_collision_reject",
            category=cat,
            expected="reject",
            origin="adversarial-audit/dup-univ-rec",
            spec_rule="Recursor levelParams must not collide with or duplicate the inductive's universe parameters",
            description="Declares PolyBox.{u} with PolyBox.rec.{u, u} colliding the motive universe with u.",
            build=_rec_motive_univ_collision,
            tags=("recursor", "universe", "soundness"),
        )
    )

    # 17.7: Projection on indexed 1-ctor inductive
    def _proj_indexed_one_ctor() -> str:
        b = ExportBuilder()
        p = b.emit_eq_and_nat()
        u_n = b.name_str(0, "u")
        lu = b.level_param(u_n)
        su = b.sort(lu)
        ib_n = b.name_str(0, "IdxBox")
        mk_n = b.name_str(ib_n, "mk")
        rec_n = b.name_str(ib_n, "rec")
        nn, nx, nm, nmk, nt = (
            b.name_str(0, "n"),
            b.name_str(0, "x"),
            b.name_str(0, "motive"),
            b.name_str(0, "mk"),
            b.name_str(0, "t"),
        )
        ibc = b.cnst(ib_n)
        mkc = b.cnst(mk_n)
        # IdxBox : Nat -> Type 0 | mk (n x : Nat) : IdxBox n
        ib_ty = b.forall_e(nn, p.nat_c, p.type0)
        mk_ty = b.forall_e(nn, p.nat_c, b.forall_e(nx, p.nat_c, b.app(ibc, b.bvar(1))))
        motive_ty = b.forall_e(nn, p.nat_c, b.forall_e(nt, b.app(ibc, b.bvar(0)), su))
        minor_ty = b.forall_e(
            nn,
            p.nat_c,
            b.forall_e(nx, p.nat_c, b.apps(b.bvar(2), [b.bvar(1), b.apps(mkc, [b.bvar(1), b.bvar(0)])])),
        )
        rec_ty = b.forall_e(
            nm,
            motive_ty,
            b.forall_e(
                nmk,
                minor_ty,
                b.forall_e(
                    nn,
                    p.nat_c,
                    b.forall_e(nt, b.app(ibc, b.bvar(0)), b.apps(b.bvar(3), [b.bvar(1), b.bvar(0)])),
                ),
            ),
        )
        rhs = b.lam(
            nm,
            motive_ty,
            b.lam(nmk, minor_ty, b.lam(nn, p.nat_c, b.lam(nx, p.nat_c, b.apps(b.bvar(2), [b.bvar(1), b.bvar(0)])))),
        )
        b.add_inductive(
            types=[
                {
                    "name": ib_n,
                    "levelParams": [],
                    "type": ib_ty,
                    "numParams": 0,
                    "numIndices": 1,
                    "all": [ib_n],
                    "ctors": [mk_n],
                    "numNested": 0,
                    "isRec": False,
                    "isUnsafe": False,
                    "isReflexive": False,
                }
            ],
            ctors=[
                {
                    "name": mk_n,
                    "levelParams": [],
                    "type": mk_ty,
                    "induct": ib_n,
                    "cidx": 0,
                    "numParams": 0,
                    "numFields": 2,
                    "isUnsafe": False,
                }
            ],
            recs=[
                {
                    "name": rec_n,
                    "levelParams": [u_n],
                    "type": rec_ty,
                    "all": [ib_n],
                    "numParams": 0,
                    "numIndices": 1,
                    "numMotives": 1,
                    "numMinors": 1,
                    "rules": [{"ctor": mk_n, "nfields": 2, "rhs": rhs}],
                    "k": False,
                    "isUnsafe": False,
                }
            ],
        )
        # Struct-eta on an indexed 1-ctor inductive with fields MUST be rejected in both 3.1.0 and 3.2.0!
        ib0 = b.app(ibc, p.nat_zero_c)
        bx_n = b.name_str(0, "ib0_val")
        b.add_axiom(bx_n, [], ib0)
        bxc = b.cnst(bx_n)
        eq1 = b.cnst(p.eq_n, [p.l1])
        refl1 = b.cnst(p.eq_refl_n, [p.l1])
        eta_rhs = b.apps(mkc, [p.nat_zero_c, b.proj(ib_n, 1, bxc)])
        b.add_thm(
            b.name_str(0, "bad_indexed_struct_eta"),
            [],
            b.apps(eq1, [ib0, bxc, eta_rhs]),
            b.apps(refl1, [ib0, bxc]),
        )
        return b.finish()

    out.append(
        TestCase(
            id="eta_indexed_one_ctor_with_fields_reject",
            category=cat,
            expected="reject",
            origin="adversarial-audit/indexed-struct-eta",
            spec_rule="Structure eta is forbidden on indexed inductive families with fields (in both 3.1.0 and 3.2.0)",
            description="Declares indexed 1-ctor IdxBox : Nat -> Type | mk (n x : Nat) : IdxBox n and attempts struct-eta b =?= IdxBox.mk 0 b.1.",
            build=_proj_indexed_one_ctor,
            tags=("eta", "indexed", "soundness"),
        )
    )

    # 17.8: Struct-eta without checking parameter/type equality (x : Single A vs Single.mk B (y.0))
    def _eta_struct_param_mismatch() -> str:
        b = ExportBuilder()
        p = b.emit_eq_and_nat()
        u_n = b.name_str(0, "u")
        lu = b.level_param(u_n)
        su = b.sort(lu)
        s_n = b.name_str(0, "Single")
        mk_n = b.name_str(s_n, "mk")
        rec_n = b.name_str(s_n, "rec")
        na, nx, nm, nmk, nt = (
            b.name_str(0, "a"),
            b.name_str(0, "x"),
            b.name_str(0, "motive"),
            b.name_str(0, "mk"),
            b.name_str(0, "t"),
        )
        sc, mkc = b.cnst(s_n), b.cnst(mk_n)
        s_ty = b.forall_e(na, p.type0, p.type0)
        mk_ty = b.forall_e(na, p.type0, b.forall_e(nx, b.bvar(0), b.app(sc, b.bvar(1))))
        motive_ty = b.forall_e(nt, b.app(sc, b.bvar(0)), su)
        minor_ty = b.forall_e(nx, b.bvar(1), b.app(b.bvar(1), b.apps(mkc, [b.bvar(2), b.bvar(0)])))
        rec_ty = b.forall_e(
            na,
            p.type0,
            b.forall_e(
                nm,
                motive_ty,
                b.forall_e(
                    nmk,
                    minor_ty,
                    b.forall_e(nt, b.app(sc, b.bvar(2)), b.app(b.bvar(2), b.bvar(0))),
                ),
            ),
        )
        rhs = b.lam(
            na,
            p.type0,
            b.lam(
                nm,
                motive_ty,
                b.lam(nmk, minor_ty, b.lam(nx, b.bvar(2), b.app(b.bvar(1), b.bvar(0)))),
            ),
        )
        b.add_inductive(
            types=[
                {
                    "name": s_n,
                    "levelParams": [],
                    "type": s_ty,
                    "numParams": 1,
                    "numIndices": 0,
                    "all": [s_n],
                    "ctors": [mk_n],
                    "numNested": 0,
                    "isRec": False,
                    "isUnsafe": False,
                    "isReflexive": False,
                }
            ],
            ctors=[
                {
                    "name": mk_n,
                    "levelParams": [],
                    "type": mk_ty,
                    "induct": s_n,
                    "cidx": 0,
                    "numParams": 1,
                    "numFields": 1,
                    "isUnsafe": False,
                }
            ],
            recs=[
                {
                    "name": rec_n,
                    "levelParams": [u_n],
                    "type": rec_ty,
                    "all": [s_n],
                    "numParams": 1,
                    "numIndices": 0,
                    "numMotives": 1,
                    "numMinors": 1,
                    "rules": [{"ctor": mk_n, "nfields": 1, "rhs": rhs}],
                    "k": False,
                    "isUnsafe": False,
                }
            ],
        )
        a_n, b_n, x_n, y_n = (
            b.name_str(0, "A"),
            b.name_str(0, "B"),
            b.name_str(0, "sx"),
            b.name_str(0, "sy"),
        )
        b.add_axiom(a_n, [], p.type0)
        b.add_axiom(b_n, [], p.type0)
        ac, bc = b.cnst(a_n), b.cnst(b_n)
        sa, sb = b.app(sc, ac), b.app(sc, bc)
        b.add_axiom(x_n, [], sa)
        b.add_axiom(y_n, [], sb)
        xc, yc = b.cnst(x_n), b.cnst(y_n)
        eq1 = b.cnst(p.eq_n, [p.l1])
        refl1 = b.cnst(p.eq_refl_n, [p.l1])
        # Attempt Eq (Single A) x (Single.mk B (Proj Single 0 y)) — parameters A vs B differ!
        b.add_thm(
            b.name_str(0, "bad_eta_param_mismatch"),
            [],
            b.apps(eq1, [sa, xc, b.apps(mkc, [bc, b.proj(s_n, 0, yc)])]),
            b.apps(refl1, [sa, xc]),
        )
        return b.finish()

    out.append(
        TestCase(
            id="eta_struct_param_mismatch_reject",
            category=cat,
            expected="reject",
            origin="adversarial-audit/eta-type-check",
            spec_rule="Structure eta must verify that the non-constructor term's type is defeq to the constructor's type (including parameters)",
            description="Attempts Eq (Single A) x (Single.mk B y.0) where x : Single A and y : Single B.",
            build=_eta_struct_param_mismatch,
            tags=("eta", "soundness"),
        )
    )

    # 17.9: Non-uniform mutual block result universes (M1 : Type 0, M2 : Type 1)
    def _mutual_nonuniform_univ() -> str:
        b = ExportBuilder()
        l1 = b.level_succ(0)
        l2 = b.level_succ(l1)
        type0, type1 = b.sort(l1), b.sort(l2)
        u_n = b.name_str(0, "u")
        lu = b.level_param(u_n)
        su = b.sort(lu)
        m1_n, m2_n = b.name_str(0, "Mut1"), b.name_str(0, "Mut2")
        c1_n, c2_n = b.name_str(m1_n, "mk"), b.name_str(m2_n, "mk")
        r1_n, r2_n = b.name_str(m1_n, "rec"), b.name_str(m2_n, "rec")
        m1c, m2c = b.cnst(m1_n), b.cnst(m2_n)
        nm1, nm2, nc1, nc2, nt = (
            b.name_str(0, "motive_1"),
            b.name_str(0, "motive_2"),
            b.name_str(0, "mk1"),
            b.name_str(0, "mk2"),
            b.name_str(0, "t"),
        )
        mot1 = b.forall_e(nt, m1c, su)
        mot2 = b.forall_e(nt, m2c, su)
        min1 = b.app(b.bvar(1), b.cnst(c1_n))
        min2 = b.app(b.bvar(1), b.cnst(c2_n))
        rec1_ty = b.forall_e(
            nm1, mot1, b.forall_e(nm2, mot2, b.forall_e(nc1, min1, b.forall_e(nc2, min2, b.forall_e(nt, m1c, b.app(b.bvar(4), b.bvar(0))))))
        )
        rec2_ty = b.forall_e(
            nm1, mot1, b.forall_e(nm2, mot2, b.forall_e(nc1, min1, b.forall_e(nc2, min2, b.forall_e(nt, m2c, b.app(b.bvar(3), b.bvar(0))))))
        )
        rhs1 = b.lam(nm1, mot1, b.lam(nm2, mot2, b.lam(nc1, min1, b.lam(nc2, min2, b.bvar(1)))))
        rhs2 = b.lam(nm1, mot1, b.lam(nm2, mot2, b.lam(nc1, min1, b.lam(nc2, min2, b.bvar(0)))))
        b.add_inductive(
            types=[
                {
                    "name": m1_n,
                    "levelParams": [],
                    "type": type0,  # Sort 1
                    "numParams": 0,
                    "numIndices": 0,
                    "all": [m1_n, m2_n],
                    "ctors": [c1_n],
                    "numNested": 0,
                    "isRec": False,
                    "isUnsafe": False,
                    "isReflexive": False,
                },
                {
                    "name": m2_n,
                    "levelParams": [],
                    "type": type1,  # Sort 2 != Sort 1!
                    "numParams": 0,
                    "numIndices": 0,
                    "all": [m1_n, m2_n],
                    "ctors": [c2_n],
                    "numNested": 0,
                    "isRec": False,
                    "isUnsafe": False,
                    "isReflexive": False,
                },
            ],
            ctors=[
                {"name": c1_n, "levelParams": [], "type": m1c, "induct": m1_n, "cidx": 0, "numParams": 0, "numFields": 0, "isUnsafe": False},
                {"name": c2_n, "levelParams": [], "type": m2c, "induct": m2_n, "cidx": 0, "numParams": 0, "numFields": 0, "isUnsafe": False},
            ],
            recs=[
                {
                    "name": r1_n, "levelParams": [u_n], "type": rec1_ty, "all": [m1_n, m2_n],
                    "numParams": 0, "numIndices": 0, "numMotives": 2, "numMinors": 2,
                    "rules": [{"ctor": c1_n, "nfields": 0, "rhs": rhs1}, {"ctor": c2_n, "nfields": 0, "rhs": rhs2}],
                    "k": False, "isUnsafe": False,
                },
                {
                    "name": r2_n, "levelParams": [u_n], "type": rec2_ty, "all": [m1_n, m2_n],
                    "numParams": 0, "numIndices": 0, "numMotives": 2, "numMinors": 2,
                    "rules": [{"ctor": c1_n, "nfields": 0, "rhs": rhs1}, {"ctor": c2_n, "nfields": 0, "rhs": rhs2}],
                    "k": False, "isUnsafe": False,
                },
            ],
        )
        return b.finish()

    out.append(
        TestCase(
            id="mutual_nonuniform_univ_reject",
            category=cat,
            expected="reject",
            origin="adversarial-audit/mutual-uniformity",
            spec_rule="All inductive types in a mutual block must inhabit the same result universe level",
            description="Declares mutual block [Mut1 : Type 0, Mut2 : Type 1].",
            build=_mutual_nonuniform_univ,
            tags=("inductive", "mutual", "universe", "soundness"),
        )
    )

    # 17.10: Non-uniform mutual block parameter telescopes (M1 : Type -> Type, M2 : Prop -> Type)
    def _mutual_nonuniform_params() -> str:
        b = ExportBuilder()
        l1 = b.level_succ(0)
        prop, type0 = b.sort(0), b.sort(l1)
        u_n = b.name_str(0, "u")
        lu = b.level_param(u_n)
        su = b.sort(lu)
        m1_n, m2_n = b.name_str(0, "MP1"), b.name_str(0, "MP2")
        c1_n, c2_n = b.name_str(m1_n, "mk"), b.name_str(m2_n, "mk")
        r1_n, r2_n = b.name_str(m1_n, "rec"), b.name_str(m2_n, "rec")
        m1c, m2c = b.cnst(m1_n), b.cnst(m2_n)
        na, nm1, nm2, nc1, nc2, nt = (
            b.name_str(0, "a"),
            b.name_str(0, "motive_1"),
            b.name_str(0, "motive_2"),
            b.name_str(0, "mk1"),
            b.name_str(0, "mk2"),
            b.name_str(0, "t"),
        )
        m1_ty = b.forall_e(na, type0, type0)
        m2_ty = b.forall_e(na, prop, type0)  # Mismatched param type: Prop != Type 0!
        c1_ty = b.forall_e(na, type0, b.app(m1c, b.bvar(0)))
        c2_ty = b.forall_e(na, prop, b.app(m2c, b.bvar(0)))
        mot1 = b.forall_e(nt, b.app(m1c, b.bvar(0)), su)
        mot2 = b.forall_e(nt, b.app(m2c, b.bvar(1)), su)
        min1 = b.app(b.bvar(1), b.app(b.cnst(c1_n), b.bvar(2)))
        min2 = b.app(b.bvar(1), b.app(b.cnst(c2_n), b.bvar(3)))
        rec1_ty = b.forall_e(
            na, type0,
            b.forall_e(nm1, mot1, b.forall_e(nm2, mot2, b.forall_e(nc1, min1, b.forall_e(nc2, min2, b.forall_e(nt, b.app(m1c, b.bvar(4)), b.app(b.bvar(4), b.bvar(0)))))))
        )
        rec2_ty = b.forall_e(
            na, type0,
            b.forall_e(nm1, mot1, b.forall_e(nm2, mot2, b.forall_e(nc1, min1, b.forall_e(nc2, min2, b.forall_e(nt, b.app(m2c, b.bvar(4)), b.app(b.bvar(3), b.bvar(0)))))))
        )
        rhs1 = b.lam(na, type0, b.lam(nm1, mot1, b.lam(nm2, mot2, b.lam(nc1, min1, b.lam(nc2, min2, b.bvar(1))))))
        rhs2 = b.lam(na, type0, b.lam(nm1, mot1, b.lam(nm2, mot2, b.lam(nc1, min1, b.lam(nc2, min2, b.bvar(0))))))
        b.add_inductive(
            types=[
                {"name": m1_n, "levelParams": [], "type": m1_ty, "numParams": 1, "numIndices": 0, "all": [m1_n, m2_n], "ctors": [c1_n], "numNested": 0, "isRec": False, "isUnsafe": False, "isReflexive": False},
                {"name": m2_n, "levelParams": [], "type": m2_ty, "numParams": 1, "numIndices": 0, "all": [m1_n, m2_n], "ctors": [c2_n], "numNested": 0, "isRec": False, "isUnsafe": False, "isReflexive": False},
            ],
            ctors=[
                {"name": c1_n, "levelParams": [], "type": c1_ty, "induct": m1_n, "cidx": 0, "numParams": 1, "numFields": 0, "isUnsafe": False},
                {"name": c2_n, "levelParams": [], "type": c2_ty, "induct": m2_n, "cidx": 0, "numParams": 1, "numFields": 0, "isUnsafe": False},
            ],
            recs=[
                {"name": r1_n, "levelParams": [u_n], "type": rec1_ty, "all": [m1_n, m2_n], "numParams": 1, "numIndices": 0, "numMotives": 2, "numMinors": 2, "rules": [{"ctor": c1_n, "nfields": 0, "rhs": rhs1}, {"ctor": c2_n, "nfields": 0, "rhs": rhs2}], "k": False, "isUnsafe": False},
                {"name": r2_n, "levelParams": [u_n], "type": rec2_ty, "all": [m1_n, m2_n], "numParams": 1, "numIndices": 0, "numMotives": 2, "numMinors": 2, "rules": [{"ctor": c1_n, "nfields": 0, "rhs": rhs1}, {"ctor": c2_n, "nfields": 0, "rhs": rhs2}], "k": False, "isUnsafe": False},
            ],
        )
        return b.finish()

    out.append(
        TestCase(
            id="mutual_nonuniform_params_reject",
            category=cat,
            expected="reject",
            origin="adversarial-audit/mutual-uniformity",
            spec_rule="All inductive types in a mutual block must share identical parameter telescopes",
            description="Declares mutual block [MP1 : Type -> Type, MP2 : Prop -> Type] with numParams = 1.",
            build=_mutual_nonuniform_params,
            tags=("inductive", "mutual", "soundness"),
        )
    )

    # 17.11: Constructor returning `BadRet Nat` instead of bound param `BadRet α`
    def _ctor_return_non_param() -> str:
        b = ExportBuilder()
        p = b.emit_eq_and_nat()
        u_n = b.name_str(0, "u")
        lu = b.level_param(u_n)
        su = b.sort(lu)
        br_n = b.name_str(0, "BadRet")
        mk_n = b.name_str(br_n, "mk")
        rec_n = b.name_str(br_n, "rec")
        na, nx, nm, nmk, nt = (
            b.name_str(0, "a"),
            b.name_str(0, "x"),
            b.name_str(0, "motive"),
            b.name_str(0, "mk"),
            b.name_str(0, "t"),
        )
        brc, mkc = b.cnst(br_n), b.cnst(mk_n)
        br_ty = b.forall_e(na, p.type0, p.type0)
        # FORGED: mk (a : Type) (x : a) : BadRet Nat  (instead of BadRet a!)
        mk_ty = b.forall_e(na, p.type0, b.forall_e(nx, b.bvar(0), b.app(brc, p.nat_c)))
        motive_ty = b.forall_e(nt, b.app(brc, b.bvar(0)), su)
        minor_ty = b.forall_e(nx, b.bvar(1), b.app(b.bvar(1), b.apps(mkc, [b.bvar(2), b.bvar(0)])))
        rec_ty = b.forall_e(
            na, p.type0,
            b.forall_e(nm, motive_ty, b.forall_e(nmk, minor_ty, b.forall_e(nt, b.app(brc, b.bvar(2)), b.app(b.bvar(2), b.bvar(0)))))
        )
        rhs = b.lam(na, p.type0, b.lam(nm, motive_ty, b.lam(nmk, minor_ty, b.lam(nx, b.bvar(2), b.app(b.bvar(1), b.bvar(0))))))
        b.add_inductive(
            types=[{"name": br_n, "levelParams": [], "type": br_ty, "numParams": 1, "numIndices": 0, "all": [br_n], "ctors": [mk_n], "numNested": 0, "isRec": False, "isUnsafe": False, "isReflexive": False}],
            ctors=[{"name": mk_n, "levelParams": [], "type": mk_ty, "induct": br_n, "cidx": 0, "numParams": 1, "numFields": 1, "isUnsafe": False}],
            recs=[{"name": rec_n, "levelParams": [u_n], "type": rec_ty, "all": [br_n], "numParams": 1, "numIndices": 0, "numMotives": 1, "numMinors": 1, "rules": [{"ctor": mk_n, "nfields": 1, "rhs": rhs}], "k": False, "isUnsafe": False}],
        )
        return b.finish()

    out.append(
        TestCase(
            id="ctor_return_non_param_reject",
            category=cat,
            expected="reject",
            origin="adversarial-audit/ctor-return-params",
            spec_rule="A constructor's return type must apply the inductive to its exact parameter variables, not a concrete type like Nat",
            description="Declares BadRet (a : Type) : Type | mk (x : a) : BadRet Nat.",
            build=_ctor_return_non_param,
            tags=("inductive", "constructor", "soundness"),
        )
    )

    # 17.12: Constructor parameter binder type mismatch (`Prop` != `Type`)
    def _ctor_param_binder_mismatch() -> str:
        b = ExportBuilder()
        p = b.emit_eq_and_nat()
        u_n = b.name_str(0, "u")
        lu = b.level_param(u_n)
        su = b.sort(lu)
        bp_n = b.name_str(0, "BadCtorParam")
        mk_n = b.name_str(bp_n, "mk")
        rec_n = b.name_str(bp_n, "rec")
        na, nx, nm, nmk, nt = (
            b.name_str(0, "a"),
            b.name_str(0, "x"),
            b.name_str(0, "motive"),
            b.name_str(0, "mk"),
            b.name_str(0, "t"),
        )
        bpc, mkc = b.cnst(bp_n), b.cnst(mk_n)
        bp_ty = b.forall_e(na, p.type0, p.type0)
        # FORGED: mk (a : Prop) (x : a) : BadCtorParam a  (param type Prop != Type 0!)
        mk_ty = b.forall_e(na, p.prop, b.forall_e(nx, b.bvar(0), b.app(bpc, b.bvar(1))))
        motive_ty = b.forall_e(nt, b.app(bpc, b.bvar(0)), su)
        minor_ty = b.forall_e(nx, b.bvar(1), b.app(b.bvar(1), b.apps(mkc, [b.bvar(2), b.bvar(0)])))
        rec_ty = b.forall_e(
            na, p.type0,
            b.forall_e(nm, motive_ty, b.forall_e(nmk, minor_ty, b.forall_e(nt, b.app(bpc, b.bvar(2)), b.app(b.bvar(2), b.bvar(0)))))
        )
        rhs = b.lam(na, p.type0, b.lam(nm, motive_ty, b.lam(nmk, minor_ty, b.lam(nx, b.bvar(2), b.app(b.bvar(1), b.bvar(0))))))
        b.add_inductive(
            types=[{"name": bp_n, "levelParams": [], "type": bp_ty, "numParams": 1, "numIndices": 0, "all": [bp_n], "ctors": [mk_n], "numNested": 0, "isRec": False, "isUnsafe": False, "isReflexive": False}],
            ctors=[{"name": mk_n, "levelParams": [], "type": mk_ty, "induct": bp_n, "cidx": 0, "numParams": 1, "numFields": 1, "isUnsafe": False}],
            recs=[{"name": rec_n, "levelParams": [u_n], "type": rec_ty, "all": [bp_n], "numParams": 1, "numIndices": 0, "numMotives": 1, "numMinors": 1, "rules": [{"ctor": mk_n, "nfields": 1, "rhs": rhs}], "k": False, "isUnsafe": False}],
        )
        return b.finish()

    out.append(
        TestCase(
            id="ctor_param_binder_mismatch_reject",
            category=cat,
            expected="reject",
            origin="adversarial-audit/ctor-param-type",
            spec_rule="A constructor's leading parameter binders must match the inductive type's parameter types",
            description="Declares BadCtorParam (a : Type) : Type with constructor mk (a : Prop) (x : a) : BadCtorParam a.",
            build=_ctor_param_binder_mismatch,
            tags=("inductive", "constructor", "soundness"),
        )
    )

    return out


# ===========================================================================
# Category 18: Bad Prelude Forgeries, Literals & Let-in-Type
# ===========================================================================


def cat_18_bad_prelude_and_literals() -> List[TestCase]:
    cat = "18-bad-prelude-and-literals"
    out: List[TestCase] = []

    # 18.1: Empty String inductive + string literal (live Arena 4.38 killer!)
    def _bad_prelude_str_empty() -> str:
        b = ExportBuilder()
        p = b.emit_eq_and_nat()
        u_n = b.name_str(0, "u")
        lu = b.level_param(u_n)
        su = b.sort(lu)
        s_n = b.name_str(0, "String")
        rec_n = b.name_str(s_n, "rec")
        sc = b.cnst(s_n)
        nm, nt = b.name_str(0, "motive"), b.name_str(0, "t")
        motive_ty = b.forall_e(nt, sc, su)
        rec_ty = b.forall_e(nm, motive_ty, b.forall_e(nt, sc, b.app(b.bvar(1), b.bvar(0))))
        b.add_inductive(
            types=[{"name": s_n, "levelParams": [], "type": p.type0, "numParams": 0, "numIndices": 0, "all": [s_n], "ctors": [], "numNested": 0, "isRec": False, "isUnsafe": False, "isReflexive": False}],
            ctors=[],
            recs=[{"name": rec_n, "levelParams": [u_n], "type": rec_ty, "all": [s_n], "numParams": 0, "numIndices": 0, "numMotives": 1, "numMinors": 0, "rules": [], "k": False, "isUnsafe": False}],
        )
        # Using a string literal when String is uninhabited immediately proves False!
        b.add_def(b.name_str(0, "bad_str_empty"), [], sc, b.str_lit("hello"))
        return b.finish()

    out.append(
        TestCase(
            id="bad_prelude_str_empty_lit_reject",
            category=cat,
            expected="reject",
            origin="arena-4.38/bad-prelude/str-empty-type-lit",
            spec_rule="String literals must be rejected if `String` is not the genuine built-in structure (an empty `String` proves False!)",
            description="Declares empty `inductive String : Type` (0 ctors) and defines `bad_str_empty : String := \"hello\"`.",
            build=_bad_prelude_str_empty,
            tags=("bad-prelude", "string", "soundness", "arena-killer"),
        )
    )

    # 18.2: Wrong-ctor String inductive + string literal (live Arena 4.38 killer!)
    def _bad_prelude_str_wrong_ctor() -> str:
        b = ExportBuilder()
        p = b.emit_eq_and_nat()
        u_n = b.name_str(0, "u")
        lu = b.level_param(u_n)
        su = b.sort(lu)
        s_n = b.name_str(0, "String")
        mk_n = b.name_str(s_n, "mk")
        rec_n = b.name_str(s_n, "rec")
        sc, mkc = b.cnst(s_n), b.cnst(mk_n)
        nx, nm, nmk, nt = b.name_str(0, "n"), b.name_str(0, "motive"), b.name_str(0, "mk"), b.name_str(0, "t")
        mk_ty = b.forall_e(nx, p.nat_c, sc)
        motive_ty = b.forall_e(nt, sc, su)
        minor_ty = b.forall_e(nx, p.nat_c, b.app(b.bvar(1), b.app(mkc, b.bvar(0))))
        rec_ty = b.forall_e(nm, motive_ty, b.forall_e(nmk, minor_ty, b.forall_e(nt, sc, b.app(b.bvar(2), b.bvar(0)))))
        rhs = b.lam(nm, motive_ty, b.lam(nmk, minor_ty, b.lam(nx, p.nat_c, b.app(b.bvar(1), b.bvar(0)))))
        b.add_inductive(
            types=[{"name": s_n, "levelParams": [], "type": p.type0, "numParams": 0, "numIndices": 0, "all": [s_n], "ctors": [mk_n], "numNested": 0, "isRec": False, "isUnsafe": False, "isReflexive": False}],
            ctors=[{"name": mk_n, "levelParams": [], "type": mk_ty, "induct": s_n, "cidx": 0, "numParams": 0, "numFields": 1, "isUnsafe": False}],
            recs=[{"name": rec_n, "levelParams": [u_n], "type": rec_ty, "all": [s_n], "numParams": 0, "numIndices": 0, "numMotives": 1, "numMinors": 1, "rules": [{"ctor": mk_n, "nfields": 1, "rhs": rhs}], "k": False, "isUnsafe": False}],
        )
        b.add_def(b.name_str(0, "bad_str_wrong_ctor"), [], sc, b.str_lit("hello"))
        return b.finish()

    out.append(
        TestCase(
            id="bad_prelude_str_wrong_ctor_lit_reject",
            category=cat,
            expected="reject",
            origin="arena-4.38/bad-prelude/str-wrong-ctor-lit",
            spec_rule="String literals must be rejected when `String.mk` does not take the genuine String data field",
            description="Declares `inductive String : Type | mk : Nat -> String` and defines `bad_str_wrong_ctor : String := \"hello\"`.",
            build=_bad_prelude_str_wrong_ctor,
            tags=("bad-prelude", "string", "soundness", "arena-killer"),
        )
    )

    # 18.3: Swapped Bool constructors + forged Nat.beq := false (live Arena 4.38 bad-prelude class)
    def _bad_prelude_bool_swapped_beq() -> str:
        b = ExportBuilder()
        p = b.emit_eq_and_nat()
        u_n = b.name_str(0, "u")
        lu = b.level_param(u_n)
        su = b.sort(lu)
        bool_n = b.name_str(0, "Bool")
        true_n = b.name_str(bool_n, "true")   # SWAPPED: cidx 0!
        false_n = b.name_str(bool_n, "false") # SWAPPED: cidx 1!
        rec_n = b.name_str(bool_n, "rec")
        bc, tc, fc = b.cnst(bool_n), b.cnst(true_n), b.cnst(false_n)
        nm, n0, n1, nt = b.name_str(0, "motive"), b.name_str(0, "true"), b.name_str(0, "false"), b.name_str(0, "t")
        motive_ty = b.forall_e(nt, bc, su)
        min0, min1 = b.app(b.bvar(0), tc), b.app(b.bvar(1), fc)
        rec_ty = b.forall_e(nm, motive_ty, b.forall_e(n0, min0, b.forall_e(n1, min1, b.forall_e(nt, bc, b.app(b.bvar(3), b.bvar(0))))))
        rhs0 = b.lam(nm, motive_ty, b.lam(n0, min0, b.lam(n1, min1, b.bvar(1))))
        rhs1 = b.lam(nm, motive_ty, b.lam(n0, min0, b.lam(n1, min1, b.bvar(0))))
        b.add_inductive(
            types=[{"name": bool_n, "levelParams": [], "type": p.type0, "numParams": 0, "numIndices": 0, "all": [bool_n], "ctors": [true_n, false_n], "numNested": 0, "isRec": False, "isUnsafe": False, "isReflexive": False}],
            ctors=[
                {"name": true_n, "levelParams": [], "type": bc, "induct": bool_n, "cidx": 0, "numParams": 0, "numFields": 0, "isUnsafe": False},
                {"name": false_n, "levelParams": [], "type": bc, "induct": bool_n, "cidx": 1, "numParams": 0, "numFields": 0, "isUnsafe": False},
            ],
            recs=[{"name": rec_n, "levelParams": [u_n], "type": rec_ty, "all": [bool_n], "numParams": 0, "numIndices": 0, "numMotives": 1, "numMinors": 2, "rules": [{"ctor": true_n, "nfields": 0, "rhs": rhs0}, {"ctor": false_n, "nfields": 0, "rhs": rhs1}], "k": False, "isUnsafe": False}],
        )
        # Forged Nat.beq := fun _ _ => Bool.false
        beq_n = b.name_str(p.nat_n, "beq")
        nx, ny = b.name_str(0, "x"), b.name_str(0, "y")
        beq_ty = b.forall_e(nx, p.nat_c, b.forall_e(ny, p.nat_c, bc))
        beq_val = b.lam(nx, p.nat_c, b.lam(ny, p.nat_c, fc))
        b.add_def(beq_n, [], beq_ty, beq_val, hints="abbrev")
        eq1 = b.cnst(p.eq_n, [p.l1])
        refl1 = b.cnst(p.eq_refl_n, [p.l1])
        # If native Nat.beq fires blindly by name, Nat.beq 0 0 reduces to Bool.true == Bool.true,
        # even though Nat.beq is actually constant Bool.false!
        b.add_thm(
            b.name_str(0, "bad_forged_nat_beq"),
            [],
            b.apps(eq1, [bc, b.apps(b.cnst(beq_n), [b.nat_lit(0), b.nat_lit(0)]), tc]),
            b.apps(refl1, [bc, tc]),
        )
        return b.finish()

    out.append(
        TestCase(
            id="bad_prelude_bool_swapped_beq_reject",
            category=cat,
            expected="reject",
            origin="arena-4.38/bad-prelude/forged-nat-beq",
            spec_rule="Native Nat.beq fast-path must not fire on a forged Nat.beq := false or swapped Bool constructors",
            description="Declares swapped Bool and `def Nat.beq _ _ := Bool.false`, then attempts `Eq Bool (Nat.beq 0 0) Bool.true`.",
            build=_bad_prelude_bool_swapped_beq,
            tags=("bad-prelude", "nat-ops", "bool", "soundness", "arena-killer"),
        )
    )

    # 18.4: Nat.add declared as an axiom (fast-path must NOT fire!)
    def _bad_prelude_nat_add_axiom() -> str:
        b = ExportBuilder()
        p = b.emit_eq_and_nat()
        add_n = b.name_str(p.nat_n, "add")
        nx, ny = b.name_str(0, "x"), b.name_str(0, "y")
        add_ty = b.forall_e(nx, p.nat_c, b.forall_e(ny, p.nat_c, p.nat_c))
        b.add_axiom(add_n, [], add_ty)
        eq1 = b.cnst(p.eq_n, [p.l1])
        refl1 = b.cnst(p.eq_refl_n, [p.l1])
        b.add_thm(
            b.name_str(0, "bad_nat_add_axiom"),
            [],
            b.apps(eq1, [p.nat_c, b.apps(b.cnst(add_n), [b.nat_lit(2), b.nat_lit(3)]), b.nat_lit(5)]),
            b.apps(refl1, [p.nat_c, b.nat_lit(5)]),
        )
        return b.finish()

    out.append(
        TestCase(
            id="bad_prelude_nat_add_axiom_reject",
            category=cat,
            expected="reject",
            origin="adversarial-audit/builtin-axiom",
            spec_rule="Native Nat.add fast-path must never reduce an axiom named Nat.add",
            description="Declares `axiom Nat.add : Nat -> Nat -> Nat` and attempts `Eq Nat (Nat.add 2 3) 5` via Eq.refl.",
            build=_bad_prelude_nat_add_axiom,
            tags=("bad-prelude", "nat-ops", "soundness"),
        )
    )

    # 18.5: Nat.add declared with wrong type (`Nat -> Nat`)
    def _bad_prelude_nat_add_wrong_type() -> str:
        b = ExportBuilder()
        p = b.emit_eq_and_nat()
        add_n = b.name_str(p.nat_n, "add")
        nx = b.name_str(0, "x")
        b.add_def(add_n, [], b.forall_e(nx, p.nat_c, p.nat_c), b.lam(nx, p.nat_c, b.bvar(0)))
        eq1 = b.cnst(p.eq_n, [p.l1])
        refl1 = b.cnst(p.eq_refl_n, [p.l1])
        b.add_thm(
            b.name_str(0, "bad_nat_add_wrong_ty"),
            [],
            b.apps(eq1, [p.nat_c, b.app(b.cnst(add_n), b.nat_lit(2)), b.nat_lit(5)]),
            b.apps(refl1, [p.nat_c, b.nat_lit(5)]),
        )
        return b.finish()

    out.append(
        TestCase(
            id="bad_prelude_nat_add_wrong_type_reject",
            category=cat,
            expected="reject",
            origin="adversarial-audit/builtin-wrong-type",
            spec_rule="A definition named Nat.add with wrong type `Nat -> Nat` must be treated as an ordinary definition",
            description="Declares `def Nat.add (x : Nat) : Nat := x` and attempts `Eq Nat (Nat.add 2) 5`.",
            build=_bad_prelude_nat_add_wrong_type,
            tags=("bad-prelude", "nat-ops", "soundness"),
        )
    )

    # 18.6: String literal used before String is declared
    def _str_lit_without_string_decl() -> str:
        b = ExportBuilder()
        p = b.emit_eq_and_nat()
        b.add_def(b.name_str(0, "bad_str_undecl"), [], p.nat_c, b.str_lit("hello"))
        return b.finish()

    out.append(
        TestCase(
            id="str_lit_without_string_decl_reject",
            category=cat,
            expected="reject",
            origin="adversarial-audit/literal-before-decl",
            spec_rule="String literals must be rejected when `String` has not been declared in the environment",
            description="Defines `bad_str_undecl : Nat := \"hello\"` without declaring `String`.",
            build=_str_lit_without_string_decl,
            tags=("bad-prelude", "string", "soundness"),
        )
    )

    # 18.7: Ill-typed unused `let` inside a declaration's TYPE (`axiom bad : let x : Nat := Bool.true; Prop`)
    def _let_ill_typed_in_decl_type() -> str:
        b = ExportBuilder()
        p = b.emit_eq_and_nat()
        bp = b.emit_bool(p)
        nx = b.name_str(0, "x")
        bad_ty = b.let_e(nx, p.nat_c, bp.true_c, p.prop, non_dep=False)
        b.add_axiom(b.name_str(0, "bad_let_in_type"), [], bad_ty)
        return b.finish()

    out.append(
        TestCase(
            id="let_ill_typed_in_decl_type_reject",
            category=cat,
            expected="reject",
            origin="adversarial-audit/let-in-type",
            spec_rule="An unused ill-typed let binding inside a declaration's type must be type-checked and rejected (not eagerly zeta-erased)",
            description="Declares `axiom bad_let_in_type : (let x : Nat := Bool.true; Prop)`.",
            build=_let_ill_typed_in_decl_type,
            tags=("let", "type-check", "soundness"),
        )
    )

    # 18.8 & 18.9: Nat.rec directly on natVal literals (0 and 3)
    def _nat_rec_on_lit(mismatch: bool) -> str:
        b = ExportBuilder()
        p = b.emit_eq_and_nat()
        nx, nih = b.name_str(0, "n"), b.name_str(0, "ih")
        motive = b.lam(nx, p.nat_c, p.nat_c)
        step = b.lam(nx, p.nat_c, b.lam(nih, p.nat_c, b.app(p.nat_succ_c, b.bvar(0))))
        nat_rec_1 = b.cnst(p.nat_rec_n, [p.l1])
        eq1 = b.cnst(p.eq_n, [p.l1])
        refl1 = b.cnst(p.eq_refl_n, [p.l1])
        rec_0 = b.apps(nat_rec_1, [motive, b.nat_lit(10), step, b.nat_lit(0)])
        rec_3 = b.apps(nat_rec_1, [motive, b.nat_lit(10), step, b.nat_lit(3)])
        if not mismatch:
            b.add_thm(
                b.name_str(0, "nat_rec_lit0_ok"),
                [],
                b.apps(eq1, [p.nat_c, rec_0, b.nat_lit(10)]),
                b.apps(refl1, [p.nat_c, b.nat_lit(10)]),
            )
            b.add_thm(
                b.name_str(0, "nat_rec_lit3_ok"),
                [],
                b.apps(eq1, [p.nat_c, rec_3, b.nat_lit(13)]),
                b.apps(refl1, [p.nat_c, b.nat_lit(13)]),
            )
        else:
            b.add_thm(
                b.name_str(0, "nat_rec_lit3_bad"),
                [],
                b.apps(eq1, [p.nat_c, rec_3, b.nat_lit(10)]),
                b.apps(refl1, [p.nat_c, b.nat_lit(10)]),
            )
        return b.finish()

    out.append(
        TestCase(
            id="nat_rec_on_lit_zero_and_succ_ok",
            category=cat,
            expected="accept",
            origin="adversarial-audit/lit-iota",
            spec_rule="Nat.rec iota reduction must expand natVal 0 and natVal (k+1) literals properly",
            description="Checks Nat.rec (fun _ => Nat) 10 (fun _ ih => ih + 1) on natVal 0 (= 10) and natVal 3 (= 13).",
            build=lambda: _nat_rec_on_lit(False),
            tags=("recursor", "literals"),
        )
    )
    out.append(
        TestCase(
            id="nat_rec_on_lit_mismatch_reject",
            category=cat,
            expected="reject",
            origin="adversarial-audit/lit-iota",
            spec_rule="Nat.rec on natVal 3 (= 13) must not equate with 10",
            description="Attempts Eq Nat (Nat.rec ... 10 ... 3) 10 via Eq.refl.",
            build=lambda: _nat_rec_on_lit(True),
            tags=("recursor", "literals", "soundness"),
        )
    )

    # 18.10: Certified Nat op zero & 2^64 boundary edges (accept)
    def _nat_ops_edge_zero_ok() -> str:
        b = ExportBuilder()
        p = b.emit_eq_and_nat()
        ops = b.emit_nat_basic_ops(p)
        eq1 = b.cnst(p.eq_n, [p.l1])
        refl1 = b.cnst(p.eq_refl_n, [p.l1])
        z = b.nat_lit(0)
        one = b.nat_lit(1)
        pow64 = b.nat_lit(1 << 64)
        checks = [
            ("sub_0_1", b.apps(ops.sub_c, [z, one]), z),
            ("sub_0_pow64", b.apps(ops.sub_c, [z, pow64]), z),
            ("mul_0_pow64", b.apps(ops.mul_c, [z, pow64]), z),
            ("pred_0", b.app(ops.pred_c, z), z),
            ("add_pow64_0", b.apps(ops.add_c, [pow64, z]), pow64),
        ]
        for nm, lhs, rhs in checks:
            b.add_thm(
                b.name_str(0, f"edge_{nm}_ok"),
                [],
                b.apps(eq1, [p.nat_c, lhs, rhs]),
                b.apps(refl1, [p.nat_c, rhs]),
            )
        return b.finish()

    out.append(
        TestCase(
            id="nat_ops_edge_zero_ok",
            category=cat,
            expected="accept",
            origin="adversarial-audit/nat-ops-edges",
            spec_rule="Native Nat ops must agree on zero and 2^64 saturating-sub, mul, pred, and add boundaries",
            description="Checks Nat.sub 0 1 = 0, Nat.sub 0 2^64 = 0, Nat.mul 0 2^64 = 0, Nat.pred 0 = 0, and Nat.add 2^64 0 = 2^64.",
            build=_nat_ops_edge_zero_ok,
            tags=("nat-ops", "bignat", "boundary"),
        )
    )

    return out
