"""Categories 01-06 of the Lean 4 Kernel Conformance & Historical Bug Suite:

01-export-integrity        — DAG ref order, duplicate names/params, loose bvars, unsafe isolation, mdata
02-universe-levels         — imax/max normalization, level-only closure distinction, undeclared params
03-conversion-opacity      — beta/zeta, thm Prop check, opaque/thm non-unfolding, @[irreducible] unfolding
04-eta-proof-irrelevance   — fun eta, struct eta, unit-like eta, Prop vs Type proof irrelevance
05-projections             — Type/Prop struct projections, wrong sname, OOB idx, recursive/indexed 1-ctor
06-inductive-positivity    — direct/double/higher-order/WHNF-hidden negative occurrences, forged all
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Callable, List

from .ndjson_builder import ExportBuilder


@dataclass(frozen=True)
class TestCase:
    id: str
    category: str
    expected: str  # "accept" or "reject"
    origin: str
    spec_rule: str
    description: str
    build: Callable[[], str]
    tags: tuple[str, ...] = ()


# ---------------------------------------------------------------------------
# Helpers for common inductive structures
# ---------------------------------------------------------------------------


def emit_pair_struct(b: ExportBuilder, p, name: str = "Pair", in_prop: bool = False) -> dict[str, int]:
    """Emit a 2-field non-recursive, non-indexed structure `Pair (a b : Sort) : Sort`."""
    u_n = b.name_str(0, "u")
    u = b.level_param(u_n)
    sort_u = b.sort(u)
    a_n = b.name_str(0, "a")
    b_n = b.name_str(0, "b")
    x_n = b.name_str(0, "x")
    y_n = b.name_str(0, "y")
    m_n = b.name_str(0, "motive")
    h_n = b.name_str(0, "h")
    t_n = b.name_str(0, "t")
    bv = [b.bvar(i) for i in range(6)]

    dom_sort = p.prop if in_prop else p.type0
    ind_n = b.name_str(0, name)
    mk_n = b.name_str(ind_n, "mk")
    rec_n = b.name_str(ind_n, "rec")
    ind_c = b.cnst(ind_n)
    mk_c = b.cnst(mk_n)

    ind_ty = b.forall_e(a_n, dom_sort, b.forall_e(b_n, dom_sort, dom_sort))
    mk_ty = b.forall_e(
        a_n,
        dom_sort,
        b.forall_e(
            b_n,
            dom_sort,
            b.forall_e(x_n, bv[1], b.forall_e(y_n, bv[1], b.apps(ind_c, [bv[3], bv[2]]))),
        ),
    )
    mot_ty = b.forall_e(t_n, b.apps(ind_c, [bv[1], bv[0]]), sort_u)
    minor_ty = b.forall_e(
        x_n,
        bv[2],
        b.forall_e(y_n, bv[2], b.app(bv[2], b.apps(mk_c, [bv[4], bv[3], bv[1], bv[0]]))),
    )
    rec_ty = b.forall_e(
        a_n,
        dom_sort,
        b.forall_e(
            b_n,
            dom_sort,
            b.forall_e(
                m_n,
                mot_ty,
                b.forall_e(
                    h_n,
                    minor_ty,
                    b.forall_e(t_n, b.apps(ind_c, [bv[3], bv[2]]), b.app(bv[2], bv[0])),
                ),
            ),
        ),
    )
    rhs = b.lam(
        a_n,
        dom_sort,
        b.lam(
            b_n,
            dom_sort,
            b.lam(
                m_n,
                mot_ty,
                b.lam(
                    h_n,
                    minor_ty,
                    b.lam(x_n, bv[3], b.lam(y_n, bv[3], b.apps(bv[2], [bv[1], bv[0]]))),
                ),
            ),
        ),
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
                "induct": ind_n,
                "cidx": 0,
                "numParams": 2,
                "numFields": 2,
            }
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
                "numMinors": 1,
                "rules": [{"ctor": mk_n, "nfields": 2, "rhs": rhs}],
                "k": False,
            }
        ],
    )
    return {"ind_n": ind_n, "mk_n": mk_n, "rec_n": rec_n, "ind_c": ind_c, "mk_c": mk_c}


def emit_rec_box(b: ExportBuilder, p, name: str = "RecBox") -> dict[str, int]:
    """Emit recursive 1-ctor inductive `RecBox : Type 0 | mk : RecBox -> RecBox`."""
    u_n = b.name_str(0, "u")
    u = b.level_param(u_n)
    sort_u = b.sort(u)
    x_n = b.name_str(0, "x")
    m_n = b.name_str(0, "motive")
    h_n = b.name_str(0, "h")
    bv = [b.bvar(i) for i in range(4)]

    ind_n = b.name_str(0, name)
    mk_n = b.name_str(ind_n, "mk")
    rec_n = b.name_str(ind_n, "rec")
    ind_c = b.cnst(ind_n)
    mk_c = b.cnst(mk_n)
    rec_u = b.cnst(rec_n, [u])

    mk_ty = b.forall_e(x_n, ind_c, ind_c)
    mot_ty = b.forall_e(x_n, ind_c, sort_u)
    minor_ty = b.forall_e(
        x_n, ind_c, b.forall_e(h_n, b.app(bv[1], bv[0]), b.app(bv[2], b.app(mk_c, bv[1])))
    )
    rec_ty = b.forall_e(
        m_n, mot_ty, b.forall_e(h_n, minor_ty, b.forall_e(x_n, ind_c, b.app(bv[2], bv[0])))
    )
    rhs = b.lam(
        m_n,
        mot_ty,
        b.lam(
            h_n,
            minor_ty,
            b.lam(x_n, ind_c, b.apps(bv[1], [bv[0], b.apps(rec_u, [bv[2], bv[1], bv[0]])])),
        ),
    )
    b.add_inductive(
        types=[
            {
                "name": ind_n,
                "levelParams": [],
                "type": p.type0,
                "numParams": 0,
                "numIndices": 0,
                "all": [ind_n],
                "ctors": [mk_n],
                "numNested": 0,
                "isRec": True,
                "isUnsafe": False,
                "isReflexive": False,
            }
        ],
        ctors=[
            {
                "name": mk_n,
                "levelParams": [],
                "type": mk_ty,
                "induct": ind_n,
                "cidx": 0,
                "numParams": 0,
                "numFields": 1,
            }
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
                "numMinors": 1,
                "rules": [{"ctor": mk_n, "nfields": 1, "rhs": rhs}],
                "k": False,
            }
        ],
    )
    return {"ind_n": ind_n, "mk_n": mk_n, "rec_n": rec_n, "ind_c": ind_c, "mk_c": mk_c}


# ---------------------------------------------------------------------------
# Category 01: Export Integrity & Declaration Rules
# ---------------------------------------------------------------------------


def cat_01_export_integrity() -> List[TestCase]:
    cat = "01-export-integrity"
    cases: List[TestCase] = []

    def t_dup_decl() -> str:
        b = ExportBuilder()
        p = b.emit_eq_and_nat()
        n = b.name_str(0, "dup_ax")
        b.add_axiom(n, [], p.nat_c)
        b.add_axiom(n, [], p.nat_c)
        return b.finish()

    cases.append(
        TestCase(
            "dup_decl_name_reject",
            cat,
            "reject",
            "Lean 4 spec",
            "env.unique_decl_name",
            "Duplicate declaration name in environment must be rejected.",
            t_dup_decl,
        )
    )

    def t_anon_decl() -> str:
        b = ExportBuilder()
        p = b.emit_eq_and_nat()
        b.add_axiom(0, [], p.nat_c)
        return b.finish()

    cases.append(
        TestCase(
            "anon_decl_name_ok",
            cat,
            "accept",
            "Lean 4 spec & Arena (other/anonymous-name-def)",
            "env.anonymous_decl_allowed",
            "Name.anonymous (ID 0) is a valid constant name in Lean's kernel and must be accepted.",
            t_anon_decl,
        )
    )

    def t_loose_bvar_def() -> str:
        b = ExportBuilder()
        p = b.emit_eq_and_nat()
        bv0 = b.bvar(0)
        b.add_def(b.name_str(0, "loose_val"), [], p.nat_c, bv0)
        return b.finish()

    cases.append(
        TestCase(
            "loose_bvar_def_reject",
            cat,
            "reject",
            "Arena bug (loose-bvar-value)",
            "expr.closed_decl",
            "Unbound de Bruijn variable BVar(0) in top-level def value must be rejected.",
            t_loose_bvar_def,
        )
    )

    def t_loose_bvar_type() -> str:
        b = ExportBuilder()
        b.emit_eq_and_nat()
        bv0 = b.bvar(0)
        b.add_axiom(b.name_str(0, "loose_ty"), [], bv0)
        return b.finish()

    cases.append(
        TestCase(
            "loose_bvar_type_reject",
            cat,
            "reject",
            "Lean 4 spec",
            "expr.closed_decl",
            "Unbound de Bruijn variable BVar(0) in top-level axiom type must be rejected.",
            t_loose_bvar_type,
        )
    )

    def t_forward_ref() -> str:
        b = ExportBuilder()
        p = b.emit_eq_and_nat()
        later_n = b.name_str(0, "declared_later")
        later_c = b.cnst(later_n)
        b.add_def(b.name_str(0, "uses_later"), [], p.nat_c, later_c)
        b.add_axiom(later_n, [], p.nat_c)
        return b.finish()

    cases.append(
        TestCase(
            "forward_ref_const_reject",
            cat,
            "reject",
            "Lean 4 spec (topological visibility)",
            "env.backward_only_refs",
            "Referencing a constant declared later in the export stream must be rejected (catches parallel Phase-2 visibility bugs).",
            t_forward_ref,
            tags=("export-order-only",),
        )
    )

    def t_unknown_const() -> str:
        b = ExportBuilder()
        p = b.emit_eq_and_nat()
        ghost = b.cnst(b.name_str(0, "NeverDeclared"))
        b.add_def(b.name_str(0, "bad_ref"), [], p.nat_c, ghost)
        return b.finish()

    cases.append(
        TestCase(
            "unknown_const_reject",
            cat,
            "reject",
            "Lean 4 spec",
            "env.const_defined",
            "Referencing an undeclared constant must be rejected.",
            t_unknown_const,
        )
    )

    def t_const_level_arity() -> str:
        b = ExportBuilder()
        p = b.emit_eq_and_nat()
        bad_eq = b.cnst(p.eq_n, [])  # Eq expects 1 universe param, given 0!
        b.add_def(b.name_str(0, "bad_arity"), [], p.type0, bad_eq)
        return b.finish()

    cases.append(
        TestCase(
            "const_level_arity_mismatch_reject",
            cat,
            "reject",
            "Arena bug (const-level-arity)",
            "level.param_arity",
            "Instantiating a constant with wrong number of universe arguments must be rejected.",
            t_const_level_arity,
        )
    )

    def t_dup_level_param() -> str:
        b = ExportBuilder()
        p = b.emit_eq_and_nat()
        u_n = b.name_str(0, "u")
        b.add_axiom(b.name_str(0, "dup_uparam"), [u_n, u_n], p.type0)
        return b.finish()

    cases.append(
        TestCase(
            "dup_level_param_reject",
            cat,
            "reject",
            "Lean 4 spec",
            "level.unique_params",
            "Declaration with duplicate universe parameter names must be rejected.",
            t_dup_level_param,
        )
    )

    def t_unsafe_from_safe() -> str:
        b = ExportBuilder()
        p = b.emit_eq_and_nat()
        un = b.name_str(0, "unsafe_nat")
        b.add_axiom(un, [], p.nat_c, is_unsafe=True)
        b.add_def(b.name_str(0, "safe_uses_unsafe"), [], p.nat_c, b.cnst(un))
        return b.finish()

    cases.append(
        TestCase(
            "unsafe_ref_from_safe_reject",
            cat,
            "reject",
            "Lean 4 spec (anti-cheat)",
            "safety.safe_no_unsafe_ref",
            "Safe declaration referencing an unsafe axiom must be rejected.",
            t_unsafe_from_safe,
        )
    )

    def t_mdata_transparent() -> str:
        b = ExportBuilder()
        p = b.emit_eq_and_nat()
        mz = b.mdata(p.nat_zero_c, {"tag": "test"})
        mt = b.mdata(p.nat_c)
        d_n = b.name_str(0, "mdata_zero")
        b.add_def(d_n, [], mt, mz)
        b.add_eq_check_thm(p, "mdata_eq", p.nat_c, b.cnst(d_n), p.nat_zero_c)
        return b.finish()

    cases.append(
        TestCase(
            "mdata_transparent_ok",
            cat,
            "accept",
            "Lean 4 spec",
            "expr.mdata_transparent",
            "Metadata wrappers (mdata) are transparent in both typing and definitional equality.",
            t_mdata_transparent,
        )
    )

    return cases


# ---------------------------------------------------------------------------
# Category 02: Universe Levels & Polymorphism
# ---------------------------------------------------------------------------


def cat_02_universe_levels() -> List[TestCase]:
    cat = "02-universe-levels"
    cases: List[TestCase] = []

    def t_imax_zero() -> str:
        b = ExportBuilder()
        p = b.emit_eq_and_nat()
        u_n = b.name_str(0, "u")
        u = b.level_param(u_n)
        imax_u_0 = b.level_imax(u, 0)
        s_imax = b.sort(imax_u_0)
        # `Sort (imax u 0) == Prop` and `Prop : Type 0 : Sort 2`, so `Eq.{2} (Type 0) (Sort (imax u 0)) Prop`!
        l2 = b.level_succ(p.l1)
        eq_2 = b.cnst(p.eq_n, [l2])
        refl_2 = b.cnst(p.eq_refl_n, [l2])
        b.add_thm(
            b.name_str(0, "imax_zero_eq"),
            [u_n],
            b.apps(eq_2, [p.type0, s_imax, p.prop]),
            b.apps(refl_2, [p.type0, p.prop]),
        )
        return b.finish()

    cases.append(
        TestCase(
            "imax_zero_collapse_ok",
            cat,
            "accept",
            "Lean 4 spec",
            "level.imax_zero",
            "imax u 0 simplifies identically to 0 (Prop).",
            t_imax_zero,
        )
    )

    def t_imax_succ() -> str:
        b = ExportBuilder()
        p = b.emit_eq_and_nat()
        u_n = b.name_str(0, "u")
        v_n = b.name_str(0, "v")
        u = b.level_param(u_n)
        v = b.level_param(v_n)
        sv = b.level_succ(v)
        l_imax = b.level_imax(u, sv)
        l_max = b.level_max(u, sv)
        # Both live in Sort (succ (max u (succ v)))
        top = b.level_succ(l_max)
        s_top = b.sort(top)
        eq_top = b.cnst(p.eq_n, [b.level_succ(top)])
        refl_top = b.cnst(p.eq_refl_n, [b.level_succ(top)])
        b.add_thm(
            b.name_str(0, "imax_succ_eq"),
            [u_n, v_n],
            b.apps(eq_top, [s_top, b.sort(l_imax), b.sort(l_max)]),
            b.apps(refl_top, [s_top, b.sort(l_max)]),
        )
        return b.finish()

    cases.append(
        TestCase(
            "imax_succ_to_max_ok",
            cat,
            "accept",
            "Lean 4 spec",
            "level.imax_succ",
            "imax u (succ v) simplifies identically to max u (succ v).",
            t_imax_succ,
            tags=("lean-4.38",),
        )
    )

    def t_max_algebra() -> str:
        b = ExportBuilder()
        p = b.emit_eq_and_nat()
        u_n, v_n, w_n = b.name_str(0, "u"), b.name_str(0, "v"), b.name_str(0, "w")
        u, v, w = b.level_param(u_n), b.level_param(v_n), b.level_param(w_n)
        lhs = b.level_max(u, b.level_max(v, b.level_max(w, u)))
        rhs = b.level_max(b.level_max(w, u), v)
        top = b.level_succ(rhs)
        s_top = b.sort(top)
        eq_top = b.cnst(p.eq_n, [b.level_succ(top)])
        refl_top = b.cnst(p.eq_refl_n, [b.level_succ(top)])
        b.add_thm(
            b.name_str(0, "max_comm_assoc_idem"),
            [u_n, v_n, w_n],
            b.apps(eq_top, [s_top, b.sort(lhs), b.sort(rhs)]),
            b.apps(refl_top, [s_top, b.sort(rhs)]),
        )
        return b.finish()

    cases.append(
        TestCase(
            "max_comm_assoc_idem_ok",
            cat,
            "accept",
            "Lean 4 spec",
            "level.max_algebra",
            "Universe max satisfies commutativity, associativity, and idempotence.",
            t_max_algebra,
        )
    )

    def t_imax_vs_max_reject() -> str:
        b = ExportBuilder()
        p = b.emit_eq_and_nat()
        u_n, v_n = b.name_str(0, "u"), b.name_str(0, "v")
        u, v = b.level_param(u_n), b.level_param(v_n)
        l_imax = b.level_imax(u, v)
        l_max = b.level_max(u, v)
        top = b.level_succ(l_max)
        s_top = b.sort(top)
        eq_top = b.cnst(p.eq_n, [b.level_succ(top)])
        refl_top = b.cnst(p.eq_refl_n, [b.level_succ(top)])
        b.add_thm(
            b.name_str(0, "imax_ne_max"),
            [u_n, v_n],
            b.apps(eq_top, [s_top, b.sort(l_imax), b.sort(l_max)]),
            b.apps(refl_top, [s_top, b.sort(l_max)]),
        )
        return b.finish()

    cases.append(
        TestCase(
            "imax_nonzero_mismatch_reject",
            cat,
            "reject",
            "Arena bug (level-imax-normalization)",
            "level.imax_not_max",
            "imax u v is NOT equal to max u v because v may be instantiated to 0.",
            t_imax_vs_max_reject,
        )
    )

    def t_undeclared_level_sort() -> str:
        b = ExportBuilder()
        b.emit_eq_and_nat()
        ghost_u = b.level_param(b.name_str(0, "ghost_u"))
        b.add_axiom(b.name_str(0, "bad_sort_param"), [], b.sort(ghost_u))
        return b.finish()

    cases.append(
        TestCase(
            "undeclared_level_param_sort_reject",
            cat,
            "reject",
            "Lean 4 spec",
            "level.param_declared",
            "Undeclared universe parameter in Sort must be rejected.",
            t_undeclared_level_sort,
        )
    )

    def t_undeclared_level_const() -> str:
        b = ExportBuilder()
        p = b.emit_eq_and_nat()
        ghost_u = b.level_param(b.name_str(0, "ghost_u"))
        eq_g = b.cnst(p.eq_n, [ghost_u])
        b.add_def(b.name_str(0, "bad_const_param"), [], p.type0, eq_g)
        return b.finish()

    cases.append(
        TestCase(
            "undeclared_level_param_const_reject",
            cat,
            "reject",
            "Arena bug (constlevels)",
            "level.param_declared",
            "Undeclared universe parameter in Const universe argument must be rejected.",
            t_undeclared_level_const,
        )
    )

    def t_type_in_type_reject() -> str:
        b = ExportBuilder()
        p = b.emit_eq_and_nat()
        b.add_def(b.name_str(0, "girard_type_in_type"), [], p.type0, p.type0)
        return b.finish()

    cases.append(
        TestCase(
            "sort_succ_level_mismatch_reject",
            cat,
            "reject",
            "Lean 4 spec (Girard's paradox)",
            "typing.sort_succ",
            "Type 0 : Type 0 (impredicative Type) must be rejected.",
            t_type_in_type_reject,
        )
    )

    def t_closure_level_subst_distinct() -> str:
        # Past Arena bug (`closure-level-subst`): two closures sharing the same body AST and
        # identical value env, differing ONLY in their universe level substitution (`u=0` vs `u=1`),
        # must NOT be treated as definitionally equal!
        b = ExportBuilder()
        p = b.emit_eq_and_nat()
        u_n = b.name_str(0, "u")
        u = b.level_param(u_n)
        l2 = b.level_succ(p.l1)
        l3 = b.level_succ(l2)
        type2 = b.sort(l2)
        x_n = b.name_str(0, "x")
        # def f.{u} (_ : Nat) : Type 1 := Sort u  (well-typed for u=0 -> Prop : Type 1, u=1 -> Type 0 : Type 1? Wait: Prop : Type 0, Type 0 : Type 1!)
        # Use `f.{u} (_ : Nat) : Sort (succ (succ u)) := Sort (succ u)`? No, make codomain identical:
        # `def wrap.{u} : Nat -> Type 1 := fun _ => Sort u` fails for u=2; instead:
        # `def g.{u} : Type u -> Type (max u 1)` or compare `f.{0} == f.{1}` via `Sort u` inside `def h.{u} (A : Type 1) := ...`
        # Cleanest: `def mkLam.{u} : Nat -> Sort (succ u) := fun _ => Sort u`
        # Wait: for `Eq` both sides must have the SAME type!
        # `def pick.{u} : (Nat -> Type 1) := ...` -> define `inductive Box.{u} : Type 0 | mk : Box.{u}`?
        # Even simpler: `axiom K.{u} : Nat` (level-polymorphic constant of fixed type `Nat`!).
        # Then `def lamK.{u} : Nat -> Nat := fun _ => K.{u}` has type `Nat -> Nat` for ALL `u`!
        # `lamK.{0}` and `lamK.{1}` have the EXACT SAME type `Nat -> Nat`, same AST body, same `env`,
        # differing ONLY in `sub` (`u := 0` vs `u := 1`) — and `lamK.{0} != lamK.{1}`!!
        k_n = b.name_str(0, "K")
        b.add_axiom(k_n, [u_n], p.nat_c)
        lamk_n = b.name_str(0, "lamK")
        nat_to_nat = b.forall_e(x_n, p.nat_c, p.nat_c)
        b.add_def(lamk_n, [u_n], nat_to_nat, b.lam(x_n, p.nat_c, b.cnst(k_n, [u])))
        b.add_eq_check_thm(
            p,
            "bad_level_closure_alias",
            nat_to_nat,
            b.cnst(lamk_n, [0]),
            b.cnst(lamk_n, [p.l1]),
        )
        return b.finish()

    cases.append(
        TestCase(
            "closure_level_subst_distinct_reject",
            cat,
            "reject",
            "Arena bug (closure-level-subst)",
            "conv.closure_level_sub",
            "Lambdas sharing identical AST body and value env but distinct universe substitutions (K.{0} vs K.{1}) must NOT compare equal.",
            t_closure_level_subst_distinct,
        )
    )

    def t_univ_poly_id() -> str:
        b = ExportBuilder()
        p = b.emit_eq_and_nat()
        u_n = b.name_str(0, "u")
        u = b.level_param(u_n)
        sort_u = b.sort(u)
        a_n, x_n = b.name_str(0, "a"), b.name_str(0, "x")
        bv0, bv1 = b.bvar(0), b.bvar(1)
        id_n = b.name_str(0, "myId")
        id_ty = b.forall_e(a_n, sort_u, b.forall_e(x_n, bv0, bv1))
        id_val = b.lam(a_n, sort_u, b.lam(x_n, bv0, bv0))
        b.add_def(id_n, [u_n], id_ty, id_val)
        id_1 = b.cnst(id_n, [p.l1])
        b.add_eq_check_thm(p, "id_nat_ok", p.nat_c, b.apps(id_1, [p.nat_c, p.nat_zero_c]), p.nat_zero_c)
        l2 = b.level_succ(p.l1)
        id_2 = b.cnst(id_n, [l2])
        b.add_eq_check_thm(
            p, "id_type0_ok", p.type0, b.apps(id_2, [p.type0, p.nat_c]), p.nat_c, eq_level=l2
        )
        return b.finish()

    cases.append(
        TestCase(
            "univ_poly_id_ok",
            cat,
            "accept",
            "Lean 4 spec",
            "level.polymorphism",
            "Universe-polymorphic identity instantiated across multiple universe levels.",
            t_univ_poly_id,
        )
    )

    return cases


# ---------------------------------------------------------------------------
# Category 03: Conversion, Reduction, Delta Heights & Opacity
# ---------------------------------------------------------------------------


def cat_03_conversion_opacity() -> List[TestCase]:
    cat = "03-conversion-opacity"
    cases: List[TestCase] = []

    def t_beta_zeta() -> str:
        b = ExportBuilder()
        p = b.emit_eq_and_nat()
        x_n = b.name_str(0, "x")
        bv0 = b.bvar(0)
        # `(fun x => let y := x; Nat.succ y) 0 == Nat.succ 0`
        body = b.let_e(x_n, p.nat_c, bv0, b.app(p.nat_succ_c, bv0))
        redex = b.app(b.lam(x_n, p.nat_c, body), p.nat_zero_c)
        b.add_eq_check_thm(p, "beta_zeta_ok", p.nat_c, redex, b.app(p.nat_succ_c, p.nat_zero_c))
        return b.finish()

    cases.append(
        TestCase(
            "beta_zeta_basic_ok",
            cat,
            "accept",
            "Lean 4 spec",
            "conv.beta_zeta",
            "Combined beta and zeta (letE) reduction equivalence.",
            t_beta_zeta,
        )
    )

    def t_thm_non_prop() -> str:
        b = ExportBuilder()
        p = b.emit_eq_and_nat()
        b.add_thm(b.name_str(0, "not_prop_thm"), [], p.nat_c, p.nat_zero_c)
        return b.finish()

    cases.append(
        TestCase(
            "thm_must_be_prop_reject",
            cat,
            "reject",
            "Lean 4 spec",
            "decl.thm_is_prop",
            "Theorem declaration whose type is not in Prop (Sort 0) must be rejected.",
            t_thm_non_prop,
        )
    )

    def t_opaque_no_unfold() -> str:
        b = ExportBuilder()
        p = b.emit_eq_and_nat()
        c_n = b.name_str(0, "op_zero")
        b.add_opaque(c_n, [], p.nat_c, p.nat_zero_c)
        b.add_eq_check_thm(p, "bad_unfold_opaque", p.nat_c, b.cnst(c_n), p.nat_zero_c)
        return b.finish()

    cases.append(
        TestCase(
            "opaque_no_unfold_reject",
            cat,
            "reject",
            "Lean 4 spec",
            "decl.opaque_no_delta",
            "Opaque declarations must NEVER unfold in kernel definitional equality.",
            t_opaque_no_unfold,
        )
    )

    def t_irreducible_def_unfolds() -> str:
        b = ExportBuilder()
        p = b.emit_eq_and_nat()
        c_n = b.name_str(0, "irred_zero")
        b.add_def(c_n, [], p.nat_c, p.nat_zero_c, hints="opaque")
        b.add_eq_check_thm(p, "ok_unfold_irred", p.nat_c, b.cnst(c_n), p.nat_zero_c)
        return b.finish()

    cases.append(
        TestCase(
            "irreducible_def_must_unfold_ok",
            cat,
            "accept",
            "Lean 4 spec (common checker mistake)",
            "decl.irreducible_def_delta",
            "A def marked @[irreducible] (hints='opaque') is ONLY a reducibility hint and MUST still unfold in the kernel.",
            t_irreducible_def_unfolds,
        )
    )

    def t_let_ill_typed_unused() -> str:
        b = ExportBuilder()
        p = b.emit_eq_and_nat()
        x_n = b.name_str(0, "unused_x")
        # `let x : Nat := Prop in 0` — unused let MUST still have its value typechecked!
        bad = b.let_e(x_n, p.nat_c, p.prop, p.nat_zero_c)
        b.add_def(b.name_str(0, "bad_unused_let"), [], p.nat_c, bad)
        return b.finish()

    cases.append(
        TestCase(
            "let_ill_typed_unused_reject",
            cat,
            "reject",
            "Lean 4 spec (common optimizer trap)",
            "typing.let_check_unused",
            "An ill-typed let binding MUST be rejected even if the bound variable is never referenced in the body.",
            t_let_ill_typed_unused,
        )
    )

    def t_let_type_not_sort() -> str:
        b = ExportBuilder()
        p = b.emit_eq_and_nat()
        x_n = b.name_str(0, "x")
        bad = b.let_e(x_n, p.nat_zero_c, p.nat_zero_c, p.nat_zero_c)
        b.add_def(b.name_str(0, "bad_let_ty"), [], p.nat_c, bad)
        return b.finish()

    cases.append(
        TestCase(
            "let_type_not_sort_reject",
            cat,
            "reject",
            "Lean 4 spec",
            "typing.let_type_is_sort",
            "A let binding whose type annotation is not a Sort must be rejected.",
            t_let_type_not_sort,
        )
    )

    def t_unfold_telescope() -> str:
        b = ExportBuilder()
        p = b.emit_eq_and_nat()
        a_n, b_n, c_n = b.name_str(0, "a"), b.name_str(0, "b"), b.name_str(0, "c")
        bv0, bv1, bv2 = b.bvar(0), b.bvar(1), b.bvar(2)
        # def pick2 (a b c : Nat) : Nat := b  (unused a, c -> tests trimmed env / bound fast path)
        pick_n = b.name_str(0, "pick2")
        ty = b.forall_e(a_n, p.nat_c, b.forall_e(b_n, p.nat_c, b.forall_e(c_n, p.nat_c, p.nat_c)))
        val = b.lam(a_n, p.nat_c, b.lam(b_n, p.nat_c, b.lam(c_n, p.nat_c, bv1)))
        b.add_def(pick_n, [], ty, val)
        one = b.app(p.nat_succ_c, p.nat_zero_c)
        two = b.app(p.nat_succ_c, one)
        lhs = b.apps(b.cnst(pick_n), [p.nat_zero_c, one, two])
        b.add_eq_check_thm(p, "pick2_ok", p.nat_c, lhs, one)
        return b.finish()

    cases.append(
        TestCase(
            "unfold_plain_trimmed_telescope_ok",
            cat,
            "accept",
            "Lean 4 spec",
            "conv.delta_lam_telescope",
            "Delta unfolding of multi-arg lambda with unused parameters matches expected argument.",
            t_unfold_telescope,
        )
    )

    return cases


# ---------------------------------------------------------------------------
# Category 04: Function Eta, Structure Eta & Proof Irrelevance
# ---------------------------------------------------------------------------


def cat_04_eta_proof_irrelevance() -> List[TestCase]:
    cat = "04-eta-proof-irrelevance"
    cases: List[TestCase] = []

    def t_fun_eta_ok() -> str:
        b = ExportBuilder()
        p = b.emit_eq_and_nat()
        x_n = b.name_str(0, "x")
        nat_to_nat = b.forall_e(x_n, p.nat_c, p.nat_c)
        f_n = b.name_str(0, "f")
        b.add_axiom(f_n, [], nat_to_nat)
        f_c = b.cnst(f_n)
        eta_f = b.lam(x_n, p.nat_c, b.app(f_c, b.bvar(0)))
        b.add_eq_check_thm(p, "fun_eta_ok", nat_to_nat, eta_f, f_c)
        return b.finish()

    cases.append(
        TestCase(
            "fun_eta_ok",
            cat,
            "accept",
            "Lean 4 spec",
            "conv.fun_eta",
            "(fun x => f x) == f by function eta equivalence.",
            t_fun_eta_ok,
        )
    )

    def t_fun_eta_mismatch() -> str:
        b = ExportBuilder()
        p = b.emit_eq_and_nat()
        x_n = b.name_str(0, "x")
        nat_to_nat = b.forall_e(x_n, p.nat_c, p.nat_c)
        f_n = b.name_str(0, "f")
        b.add_axiom(f_n, [], nat_to_nat)
        f_c = b.cnst(f_n)
        bad = b.lam(x_n, p.nat_c, b.app(f_c, p.nat_zero_c))
        b.add_eq_check_thm(p, "fun_eta_bad", nat_to_nat, bad, f_c)
        return b.finish()

    cases.append(
        TestCase(
            "fun_eta_mismatch_reject",
            cat,
            "reject",
            "Lean 4 spec",
            "conv.fun_eta",
            "(fun _ => f 0) != f must be rejected.",
            t_fun_eta_mismatch,
        )
    )

    def t_proof_irrel_prop() -> str:
        b = ExportBuilder()
        p = b.emit_eq_and_nat()
        q_n = b.name_str(0, "Q")
        b.add_axiom(q_n, [], p.prop)
        q_c = b.cnst(q_n)
        h1_n, h2_n = b.name_str(0, "h1"), b.name_str(0, "h2")
        b.add_axiom(h1_n, [], q_c)
        b.add_axiom(h2_n, [], q_c)
        b.add_eq_check_thm(p, "proof_irrel_ok", q_c, b.cnst(h1_n), b.cnst(h2_n), eq_level=0)
        return b.finish()

    cases.append(
        TestCase(
            "proof_irrelevance_prop_ok",
            cat,
            "accept",
            "Lean 4 spec",
            "conv.proof_irrelevance",
            "Two distinct axioms inhabiting the same Prop are definitionally equal.",
            t_proof_irrel_prop,
        )
    )

    def t_proof_irrel_type_reject() -> str:
        b = ExportBuilder()
        p = b.emit_eq_and_nat()
        bp = b.emit_bool(p)
        b.add_eq_check_thm(p, "bool_distinct_bad", bp.bool_c, bp.false_c, bp.true_c)
        return b.finish()

    cases.append(
        TestCase(
            "proof_irrelevance_type_reject",
            cat,
            "reject",
            "Lean 4 spec",
            "conv.no_irrel_in_type",
            "Distinct constructors Bool.false and Bool.true in Type 0 must NOT compare equal.",
            t_proof_irrel_type_reject,
        )
    )

    def t_struct_eta_ok() -> str:
        b = ExportBuilder()
        p = b.emit_eq_and_nat()
        pr = emit_pair_struct(b, p)
        pair_nn = b.apps(pr["ind_c"], [p.nat_c, p.nat_c])
        ax_n = b.name_str(0, "mypair")
        b.add_axiom(ax_n, [], pair_nn)
        ax_c = b.cnst(ax_n)
        rebuilt = b.apps(
            pr["mk_c"],
            [p.nat_c, p.nat_c, b.proj(pr["ind_n"], 0, ax_c), b.proj(pr["ind_n"], 1, ax_c)],
        )
        b.add_eq_check_thm(p, "struct_eta_ok", pair_nn, rebuilt, ax_c)
        return b.finish()

    cases.append(
        TestCase(
            "struct_eta_basic_ok",
            cat,
            "accept",
            "Lean 4 spec",
            "conv.struct_eta",
            "Pair.mk (Pair.0 p) (Pair.1 p) == p by structure eta.",
            t_struct_eta_ok,
        )
    )

    def t_unit_eta_ok() -> str:
        b = ExportBuilder()
        p = b.emit_eq_and_nat()
        u_n = b.name_str(0, "u")
        u = b.level_param(u_n)
        sort_u = b.sort(u)
        m_n, h_n, x_n = b.name_str(0, "motive"), b.name_str(0, "h"), b.name_str(0, "x")
        bv0, bv2 = b.bvar(0), b.bvar(2)
        un = b.name_str(0, "MyUnit")
        mk = b.name_str(un, "mk")
        rec = b.name_str(un, "rec")
        uc, mkc = b.cnst(un), b.cnst(mk)
        mot_ty = b.forall_e(x_n, uc, sort_u)
        min_ty = b.app(bv0, mkc)
        rec_ty = b.forall_e(m_n, mot_ty, b.forall_e(h_n, min_ty, b.forall_e(x_n, uc, b.app(bv2, bv0))))
        rhs = b.lam(m_n, mot_ty, b.lam(h_n, min_ty, bv0))
        b.add_inductive(
            types=[
                {
                    "name": un,
                    "levelParams": [],
                    "type": p.type0,
                    "numParams": 0,
                    "numIndices": 0,
                    "all": [un],
                    "ctors": [mk],
                    "numNested": 0,
                    "isRec": False,
                    "isUnsafe": False,
                    "isReflexive": False,
                }
            ],
            ctors=[
                {
                    "name": mk,
                    "levelParams": [],
                    "type": uc,
                    "induct": un,
                    "cidx": 0,
                    "numParams": 0,
                    "numFields": 0,
                }
            ],
            recs=[
                {
                    "name": rec,
                    "levelParams": [u_n],
                    "type": rec_ty,
                    "all": [un],
                    "numParams": 0,
                    "numIndices": 0,
                    "numMotives": 1,
                    "numMinors": 1,
                    "rules": [{"ctor": mk, "nfields": 0, "rhs": rhs}],
                    "k": False,
                }
            ],
        )
        ax_n = b.name_str(0, "u_ax")
        b.add_axiom(ax_n, [], uc)
        b.add_eq_check_thm(p, "unit_eta_ok", uc, mkc, b.cnst(ax_n))
        return b.finish()

    cases.append(
        TestCase(
            "unit_like_struct_eta_ok",
            cat,
            "accept",
            "Lean 4 spec",
            "conv.unit_struct_eta",
            "0-field non-indexed structure MyUnit satisfies eta (MyUnit.mk == u).",
            t_unit_eta_ok,
        )
    )

    def t_indexed_zero_field_no_eta() -> str:
        # `inductive IdxUnit : Nat -> Type 0 | mk : IdxUnit 0` — indexed 0-field inductive MUST NOT have eta!
        b = ExportBuilder()
        p = b.emit_eq_and_nat()
        u_n = b.name_str(0, "u")
        u = b.level_param(u_n)
        sort_u = b.sort(u)
        n_n, m_n, h_n, t_n = (
            b.name_str(0, "n"),
            b.name_str(0, "motive"),
            b.name_str(0, "h"),
            b.name_str(0, "t"),
        )
        bv = [b.bvar(i) for i in range(4)]
        ind_n = b.name_str(0, "IdxUnit")
        mk_n = b.name_str(ind_n, "mk")
        rec_n = b.name_str(ind_n, "rec")
        ind_c, mk_c = b.cnst(ind_n), b.cnst(mk_n)
        ind_ty = b.forall_e(n_n, p.nat_c, p.type0)
        mk_ty = b.app(ind_c, p.nat_zero_c)
        mot_ty = b.forall_e(n_n, p.nat_c, b.forall_e(t_n, b.app(ind_c, bv[0]), sort_u))
        min_ty = b.apps(bv[0], [p.nat_zero_c, mk_c])
        rec_ty = b.forall_e(
            m_n,
            mot_ty,
            b.forall_e(
                h_n,
                min_ty,
                b.forall_e(n_n, p.nat_c, b.forall_e(t_n, b.app(ind_c, bv[0]), b.apps(bv[3], [bv[1], bv[0]]))),
            ),
        )
        rhs = b.lam(m_n, mot_ty, b.lam(h_n, min_ty, bv[0]))
        b.add_inductive(
            types=[
                {
                    "name": ind_n,
                    "levelParams": [],
                    "type": ind_ty,
                    "numParams": 0,
                    "numIndices": 1,
                    "all": [ind_n],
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
                    "induct": ind_n,
                    "cidx": 0,
                    "numParams": 0,
                    "numFields": 0,
                }
            ],
            recs=[
                {
                    "name": rec_n,
                    "levelParams": [u_n],
                    "type": rec_ty,
                    "all": [ind_n],
                    "numParams": 0,
                    "numIndices": 1,
                    "numMotives": 1,
                    "numMinors": 1,
                    "rules": [{"ctor": mk_n, "nfields": 0, "rhs": rhs}],
                    "k": False,
                }
            ],
        )
        ax_n = b.name_str(0, "ix_u")
        b.add_axiom(ax_n, [], mk_ty)
        b.add_eq_check_thm(p, "bad_indexed_eta", mk_ty, mk_c, b.cnst(ax_n))
        return b.finish()

    cases.append(
        TestCase(
            "indexed_zero_field_no_eta_reject",
            cat,
            "reject",
            "Lean 4 spec (common checker bug)",
            "conv.no_eta_indexed",
            "Indexed 0-field inductive (IdxUnit : Nat -> Type 0) must NOT allow structure eta.",
            t_indexed_zero_field_no_eta,
        )
    )

    def t_rec_one_ctor_no_eta() -> str:
        b = ExportBuilder()
        p = b.emit_eq_and_nat()
        rb = emit_rec_box(b, p)
        ax_n = b.name_str(0, "rb")
        b.add_axiom(ax_n, [], rb["ind_c"])
        ax_c = b.cnst(ax_n)
        rebuilt = b.app(rb["mk_c"], b.proj(rb["ind_n"], 0, ax_c))
        b.add_eq_check_thm(p, "bad_rec_eta", rb["ind_c"], rebuilt, ax_c)
        return b.finish()

    cases.append(
        TestCase(
            "recursive_one_ctor_no_eta_reject",
            cat,
            "reject",
            "Lean 4 spec (common checker bug)",
            "conv.no_eta_recursive",
            "Recursive 1-ctor inductive RecBox allows projection .0, but MUST NOT allow structure eta.",
            t_rec_one_ctor_no_eta,
        )
    )

    return cases


# ---------------------------------------------------------------------------
# Category 05: Structure Projections & Prop Restrictions
# ---------------------------------------------------------------------------


def cat_05_projections() -> List[TestCase]:
    cat = "05-projections"
    cases: List[TestCase] = []

    def t_proj_type_ok() -> str:
        b = ExportBuilder()
        p = b.emit_eq_and_nat()
        pr = emit_pair_struct(b, p)
        one = b.app(p.nat_succ_c, p.nat_zero_c)
        val = b.apps(pr["mk_c"], [p.nat_c, p.nat_c, p.nat_zero_c, one])
        b.add_eq_check_thm(p, "proj0_ok", p.nat_c, b.proj(pr["ind_n"], 0, val), p.nat_zero_c)
        b.add_eq_check_thm(p, "proj1_ok", p.nat_c, b.proj(pr["ind_n"], 1, val), one)
        return b.finish()

    cases.append(
        TestCase(
            "proj_type_struct_ok",
            cat,
            "accept",
            "Lean 4 spec",
            "proj.reduce_type",
            "Standard .0 and .1 projections on a Type structure.",
            t_proj_type_ok,
        )
    )

    def t_proj_prop_prop_ok() -> str:
        b = ExportBuilder()
        p = b.emit_eq_and_nat()
        pr = emit_pair_struct(b, p, name="MyAnd", in_prop=True)
        q1, q2 = b.name_str(0, "P"), b.name_str(0, "Q")
        b.add_axiom(q1, [], p.prop)
        b.add_axiom(q2, [], p.prop)
        q1c, q2c = b.cnst(q1), b.cnst(q2)
        h_n = b.name_str(0, "h_and")
        b.add_axiom(h_n, [], b.apps(pr["ind_c"], [q1c, q2c]))
        b.add_thm(b.name_str(0, "and_left"), [], q1c, b.proj(pr["ind_n"], 0, b.cnst(h_n)))
        return b.finish()

    cases.append(
        TestCase(
            "proj_prop_struct_prop_field_ok",
            cat,
            "accept",
            "Lean 4 spec",
            "proj.prop_to_prop",
            "Projecting a Prop field from a Prop structure (MyAnd.0) is allowed.",
            t_proj_prop_prop_ok,
        )
    )

    def t_proj_prop_data_reject() -> str:
        # `inductive PropBox : Prop | mk : Nat -> PropBox` — projecting `.0 : Nat` MUST be rejected!
        b = ExportBuilder()
        p = b.emit_eq_and_nat()
        x_n, m_n, h_n = b.name_str(0, "x"), b.name_str(0, "motive"), b.name_str(0, "h")
        bv0, bv1, bv2 = b.bvar(0), b.bvar(1), b.bvar(2)
        ind_n = b.name_str(0, "PropBox")
        mk_n = b.name_str(ind_n, "mk")
        rec_n = b.name_str(ind_n, "rec")
        ind_c, mk_c = b.cnst(ind_n), b.cnst(mk_n)
        mk_ty = b.forall_e(x_n, p.nat_c, ind_c)
        mot_ty = b.forall_e(x_n, ind_c, p.prop)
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
            ctors=[
                {
                    "name": mk_n,
                    "levelParams": [],
                    "type": mk_ty,
                    "induct": ind_n,
                    "cidx": 0,
                    "numParams": 0,
                    "numFields": 1,
                }
            ],
            recs=[
                {
                    "name": rec_n,
                    "levelParams": [],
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
        pb_n = b.name_str(0, "pb")
        b.add_axiom(pb_n, [], ind_c)
        b.add_def(b.name_str(0, "extract_nat_from_prop"), [], p.nat_c, b.proj(ind_n, 0, b.cnst(pb_n)))
        return b.finish()

    cases.append(
        TestCase(
            "proj_prop_struct_data_field_reject",
            cat,
            "reject",
            "Lean 4 spec (soundness critical)",
            "proj.no_data_from_prop",
            "Projecting a non-Prop (Nat) field out of a Prop structure destroys proof irrelevance and must be rejected.",
            t_proj_prop_data_reject,
        )
    )

    def t_proj_non_structure_reject() -> str:
        b = ExportBuilder()
        p = b.emit_eq_and_nat()
        bp = b.emit_bool(p)
        b.add_def(b.name_str(0, "bad_bool_proj"), [], bp.bool_c, b.proj(bp.bool_n, 0, bp.false_c))
        return b.finish()

    cases.append(
        TestCase(
            "proj_non_structure_multi_ctor_reject",
            cat,
            "reject",
            "Arena bug (proj-non-structure)",
            "proj.single_ctor_only",
            "Projecting on a multi-constructor inductive (Bool) must be rejected.",
            t_proj_non_structure_reject,
        )
    )

    def t_proj_wrong_sname_reject() -> str:
        b = ExportBuilder()
        p = b.emit_eq_and_nat()
        p1 = emit_pair_struct(b, p, name="PairA")
        p2 = emit_pair_struct(b, p, name="PairB")
        val_a = b.apps(p1["mk_c"], [p.nat_c, p.nat_c, p.nat_zero_c, p.nat_zero_c])
        # Project using PairB's name on a PairA value!
        b.add_def(b.name_str(0, "wrong_sname"), [], p.nat_c, b.proj(p2["ind_n"], 0, val_a))
        return b.finish()

    cases.append(
        TestCase(
            "proj_wrong_sname_reject",
            cat,
            "reject",
            "leanprover/lean4 (kernelProjSname)",
            "proj.sname_match",
            "Proj(PairB, 0, val_of_PairA) with mismatched struct name must be rejected.",
            t_proj_wrong_sname_reject,
        )
    )

    def t_proj_oob_reject() -> str:
        b = ExportBuilder()
        p = b.emit_eq_and_nat()
        pr = emit_pair_struct(b, p)
        val = b.apps(pr["mk_c"], [p.nat_c, p.nat_c, p.nat_zero_c, p.nat_zero_c])
        b.add_def(b.name_str(0, "proj_oob"), [], p.nat_c, b.proj(pr["ind_n"], 2, val))
        return b.finish()

    cases.append(
        TestCase(
            "proj_index_oob_reject",
            cat,
            "reject",
            "Lean 4 spec",
            "proj.idx_in_bounds",
            "Projection index >= numFields must be rejected.",
            t_proj_oob_reject,
        )
    )

    def t_proj_rec_one_ctor_ok() -> str:
        b = ExportBuilder()
        p = b.emit_eq_and_nat()
        rb = emit_rec_box(b, p)
        ax_n = b.name_str(0, "rb0")
        b.add_axiom(ax_n, [], rb["ind_c"])
        ax_c = b.cnst(ax_n)
        wrapped = b.app(rb["mk_c"], ax_c)
        b.add_eq_check_thm(p, "proj_rec_ok", rb["ind_c"], b.proj(rb["ind_n"], 0, wrapped), ax_c)
        return b.finish()

    cases.append(
        TestCase(
            "proj_recursive_one_ctor_ok",
            cat,
            "accept",
            "Lean 4 spec",
            "proj.recursive_one_ctor",
            "Projection .0 on a recursive 1-ctor inductive (RecBox) IS allowed (unlike eta).",
            t_proj_rec_one_ctor_ok,
        )
    )

    return cases


# ---------------------------------------------------------------------------
# Category 06: Inductive Strict Positivity & Well-Formedness
# ---------------------------------------------------------------------------


def cat_06_inductive_positivity() -> List[TestCase]:
    cat = "06-inductive-positivity"
    cases: List[TestCase] = []

    def _emit_bad_positivity(ctor_builder: Callable[[ExportBuilder, object, int], int], name: str) -> str:
        b = ExportBuilder()
        p = b.emit_eq_and_nat()
        u_n = b.name_str(0, "u")
        u = b.level_param(u_n)
        sort_u = b.sort(u)
        x_n, m_n, h_n = b.name_str(0, "x"), b.name_str(0, "motive"), b.name_str(0, "h")
        bv0, bv1, bv2 = b.bvar(0), b.bvar(1), b.bvar(2)
        ind_n = b.name_str(0, name)
        mk_n = b.name_str(ind_n, "mk")
        rec_n = b.name_str(ind_n, "rec")
        ind_c, mk_c = b.cnst(ind_n), b.cnst(mk_n)
        field_ty = ctor_builder(b, p, ind_c)
        mk_ty = b.forall_e(x_n, field_ty, ind_c)
        mot_ty = b.forall_e(x_n, ind_c, sort_u)
        min_ty = b.forall_e(x_n, field_ty, b.app(bv1, b.app(mk_c, bv0)))
        rec_ty = b.forall_e(m_n, mot_ty, b.forall_e(h_n, min_ty, b.forall_e(x_n, ind_c, b.app(bv2, bv0))))
        rhs = b.lam(m_n, mot_ty, b.lam(h_n, min_ty, b.lam(x_n, field_ty, b.app(bv1, bv0))))
        b.add_inductive(
            types=[
                {
                    "name": ind_n,
                    "levelParams": [],
                    "type": p.type0,
                    "numParams": 0,
                    "numIndices": 0,
                    "all": [ind_n],
                    "ctors": [mk_n],
                    "numNested": 0,
                    "isRec": True,
                    "isUnsafe": False,
                    "isReflexive": False,
                }
            ],
            ctors=[
                {
                    "name": mk_n,
                    "levelParams": [],
                    "type": mk_ty,
                    "induct": ind_n,
                    "cidx": 0,
                    "numParams": 0,
                    "numFields": 1,
                }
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
                    "numMinors": 1,
                    "rules": [{"ctor": mk_n, "nfields": 1, "rhs": rhs}],
                    "k": False,
                }
            ],
        )
        return b.finish()

    cases.append(
        TestCase(
            "positivity_direct_negative_reject",
            cat,
            "reject",
            "Lean 4 spec (soundness critical)",
            "inductive.strict_positivity",
            "Direct negative occurrence `Bad | mk : (Bad -> Nat) -> Bad` violates strict positivity.",
            lambda: _emit_bad_positivity(
                lambda b, p, ind_c: b.forall_e(b.name_str(0, "a"), ind_c, p.nat_c), "NegBad"
            ),
        )
    )

    cases.append(
        TestCase(
            "positivity_double_negative_reject",
            cat,
            "reject",
            "Lean 4 spec (soundness critical)",
            "inductive.strict_positivity",
            "Non-strictly-positive double negation `Bad | mk : ((Bad -> Nat) -> Nat) -> Bad` must be rejected.",
            lambda: _emit_bad_positivity(
                lambda b, p, ind_c: b.forall_e(
                    b.name_str(0, "f"), b.forall_e(b.name_str(0, "a"), ind_c, p.nat_c), p.nat_c
                ),
                "DblNegBad",
            ),
        )
    )

    def t_whnf_hidden_neg() -> str:
        b = ExportBuilder()
        p = b.emit_eq_and_nat()
        a_n = b.name_str(0, "a")
        neg_n = b.name_str(0, "NegAlias")
        b.add_def(
            neg_n,
            [],
            b.forall_e(a_n, p.type0, p.type0),
            b.lam(a_n, p.type0, b.forall_e(b.name_str(0, "x"), b.bvar(0), p.nat_c)),
        )
        neg_c = b.cnst(neg_n)
        u_n = b.name_str(0, "u")
        u = b.level_param(u_n)
        sort_u = b.sort(u)
        x_n, m_n, h_n = b.name_str(0, "x"), b.name_str(0, "motive"), b.name_str(0, "h")
        bv0, bv1, bv2 = b.bvar(0), b.bvar(1), b.bvar(2)
        ind_n = b.name_str(0, "HiddenNeg")
        mk_n = b.name_str(ind_n, "mk")
        rec_n = b.name_str(ind_n, "rec")
        ind_c, mk_c = b.cnst(ind_n), b.cnst(mk_n)
        field_ty = b.app(neg_c, ind_c)
        mk_ty = b.forall_e(x_n, field_ty, ind_c)
        mot_ty = b.forall_e(x_n, ind_c, sort_u)
        min_ty = b.forall_e(x_n, field_ty, b.app(bv1, b.app(mk_c, bv0)))
        rec_ty = b.forall_e(m_n, mot_ty, b.forall_e(h_n, min_ty, b.forall_e(x_n, ind_c, b.app(bv2, bv0))))
        rhs = b.lam(m_n, mot_ty, b.lam(h_n, min_ty, b.lam(x_n, field_ty, b.app(bv1, bv0))))
        b.add_inductive(
            types=[
                {
                    "name": ind_n,
                    "levelParams": [],
                    "type": p.type0,
                    "numParams": 0,
                    "numIndices": 0,
                    "all": [ind_n],
                    "ctors": [mk_n],
                    "numNested": 0,
                    "isRec": True,
                    "isUnsafe": False,
                    "isReflexive": False,
                }
            ],
            ctors=[
                {
                    "name": mk_n,
                    "levelParams": [],
                    "type": mk_ty,
                    "induct": ind_n,
                    "cidx": 0,
                    "numParams": 0,
                    "numFields": 1,
                }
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
                    "numMinors": 1,
                    "rules": [{"ctor": mk_n, "nfields": 1, "rhs": rhs}],
                    "k": False,
                }
            ],
        )
        return b.finish()

    cases.append(
        TestCase(
            "positivity_whnf_hidden_negative_reject",
            cat,
            "reject",
            "Lean 4 spec (soundness critical)",
            "inductive.positivity_whnf",
            "Negative occurrence hidden behind a transparent `def NegAlias A := A -> Nat` must be unfolded and rejected.",
            t_whnf_hidden_neg,
        )
    )

    def t_strict_pos_tree_ok() -> str:
        # `inductive InfTree : Type 0 | leaf : InfTree | node : (Nat -> InfTree) -> InfTree`
        b = ExportBuilder()
        p = b.emit_eq_and_nat()
        u_n = b.name_str(0, "u")
        u = b.level_param(u_n)
        sort_u = b.sort(u)
        n_n, f_n, m_n, ml_n, mn_n, ih_n, t_n = (
            b.name_str(0, s) for s in ("n", "f", "motive", "leaf", "node", "ih", "t")
        )
        bv = [b.bvar(i) for i in range(6)]
        ind_n = b.name_str(0, "InfTree")
        leaf_n = b.name_str(ind_n, "leaf")
        node_n = b.name_str(ind_n, "node")
        rec_n = b.name_str(ind_n, "rec")
        ind_c, leaf_c, node_c = b.cnst(ind_n), b.cnst(leaf_n), b.cnst(node_n)
        rec_u = b.cnst(rec_n, [u])
        fn_ty = b.forall_e(n_n, p.nat_c, ind_c)
        node_ty = b.forall_e(f_n, fn_ty, ind_c)
        mot_ty = b.forall_e(t_n, ind_c, sort_u)
        ml_ty = b.app(bv[0], leaf_c)
        # Inside minor_node: motive=1, leaf=0 -> wait: binders before node_minor are [motive=1, ml=0]!
        # Inside `forall f : Nat -> InfTree, (forall n : Nat, motive (f n)) -> motive (node f)`:
        # binders for ih arg: [motive=3, ml=2, f=1, n=0] -> motive is bv[3], f is bv[1], n is bv[0]
        # binders for return: [motive=3, ml=2, f=1, ih=0] -> motive is bv[3], f is bv[1]
        ih_ty = b.forall_e(n_n, p.nat_c, b.app(bv[3], b.app(bv[1], bv[0])))
        mn_ty = b.forall_e(f_n, fn_ty, b.forall_e(ih_n, ih_ty, b.app(bv[3], b.app(node_c, bv[1]))))
        rec_ty = b.forall_e(
            m_n,
            mot_ty,
            b.forall_e(ml_n, ml_ty, b.forall_e(mn_n, mn_ty, b.forall_e(t_n, ind_c, b.app(bv[3], bv[0])))),
        )
        rhs_l = b.lam(m_n, mot_ty, b.lam(ml_n, ml_ty, b.lam(mn_n, mn_ty, bv[1])))
        # rhs_n: lam motive, ml, mn, f => mn f (fun n => rec motive ml mn (f n))
        # inside `fun n => ...`: [motive=4, ml=3, mn=2, f=1, n=0]
        ih_fn = b.lam(n_n, p.nat_c, b.apps(rec_u, [bv[4], bv[3], bv[2], b.app(bv[1], bv[0])]))
        rhs_n = b.lam(
            m_n, mot_ty, b.lam(ml_n, ml_ty, b.lam(mn_n, mn_ty, b.lam(f_n, fn_ty, b.apps(bv[1], [bv[0], ih_fn]))))
        )
        b.add_inductive(
            types=[
                {
                    "name": ind_n,
                    "levelParams": [],
                    "type": p.type0,
                    "numParams": 0,
                    "numIndices": 0,
                    "all": [ind_n],
                    "ctors": [leaf_n, node_n],
                    "numNested": 0,
                    "isRec": True,
                    "isUnsafe": False,
                    "isReflexive": True,
                }
            ],
            ctors=[
                {
                    "name": leaf_n,
                    "levelParams": [],
                    "type": ind_c,
                    "induct": ind_n,
                    "cidx": 0,
                    "numParams": 0,
                    "numFields": 0,
                },
                {
                    "name": node_n,
                    "levelParams": [],
                    "type": node_ty,
                    "induct": ind_n,
                    "cidx": 1,
                    "numParams": 0,
                    "numFields": 1,
                },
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
                        {"ctor": leaf_n, "nfields": 0, "rhs": rhs_l},
                        {"ctor": node_n, "nfields": 1, "rhs": rhs_n},
                    ],
                    "k": False,
                }
            ],
        )
        return b.finish()

    cases.append(
        TestCase(
            "positivity_reflexive_fun_codomain_ok",
            cat,
            "accept",
            "Lean 4 spec",
            "inductive.reflexive_positive",
            "Reflexive strictly positive inductive `InfTree | node : (Nat -> InfTree) -> InfTree` must be accepted.",
            t_strict_pos_tree_ok,
        )
    )

    return cases
