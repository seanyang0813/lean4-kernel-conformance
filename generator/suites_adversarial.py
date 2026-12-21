"""Categories 13-16 of the Lean 4 Kernel Conformance & Adversarial Audit Suite:

13-cache-state-isolation       — Cross-declaration cache poisoning, level-param isolation, safety-mode & opaque isolation
14-binder-scope-infer-paths    — infer-only (type_of) vs check dual paths, FVar aliasing, escaping let, bvar >= 64, pervasive MData
15-fastpath-opt-traps          — K-rec false index eq, unused-arg dependent domain, poly Prop Proj, Quot over-app, eta asymmetry
16-sentinels-names-boundaries  — Macro-scope names, u64 numeric name & BigNat boundaries, anti-hash-consing duplicate ie IDs
"""

from __future__ import annotations

from typing import List

from .ndjson_builder import ExportBuilder
from .suites_core import TestCase, emit_pair_struct


# ===========================================================================
# Category 13: Cross-Declaration Cache & State Isolation
# ===========================================================================


def cat_13_cache_state_isolation() -> List[TestCase]:
    cat = "13-cache-state-isolation"
    out: List[TestCase] = []

    # 13.1: Overlay/session level-param leak across declarations (Issue #9 class)
    def _cache_overlay_level_leak() -> str:
        b = ExportBuilder()
        u_n = b.name_str(0, "u")
        lu = b.level_param(u_n)
        su = b.sort(lu)
        su1 = b.sort(b.level_succ(lu))
        b.add_def(b.name_str(0, "decl1_with_u"), [u_n], su1, su)
        # Reuses exact same `ie` nodes `su` and `su1`, but with empty levelParams!
        b.add_def(b.name_str(0, "decl2_missing_u"), [], su1, su)
        return b.finish()

    out.append(
        TestCase(
            id="cache_overlay_level_leak_reject",
            category=cat,
            expected="reject",
            origin="adversarial-audit/cache-isolation",
            spec_rule="Universe parameters must be validated per declaration; cached values from decl1 must not bypass decl2's levelParam scope",
            description="Decl 1 declares [u] and checks Sort u : Sort (u+1); Decl 2 declares [] and reuses the exact same ie nodes.",
            build=_cache_overlay_level_leak,
            tags=("cache", "universe", "soundness"),
        )
    )

    # 13.2: Swapped universe parameters across declarations (reject)
    def _cache_swapped_level_params_reject() -> str:
        b = ExportBuilder()
        p = b.emit_eq_and_nat()
        u_n = b.name_str(0, "u")
        v_n = b.name_str(0, "v")
        lu = b.level_param(u_n)
        lv = b.level_param(v_n)
        lmax = b.level_max(lu, lv)
        lmax1 = b.level_succ(lmax)
        smax = b.sort(lmax)
        smax1 = b.sort(lmax1)
        p_n = b.name_str(0, "PolyTy")
        # PolyTy.{u, v} : Sort (max u v)
        b.add_axiom(p_n, [u_n, v_n], smax)
        p_uv = b.cnst(p_n, [lu, lv])
        p_vu = b.cnst(p_n, [lv, lu])
        eq_m = b.cnst(p.eq_n, [lmax1])
        refl_m = b.cnst(p.eq_refl_n, [lmax1])
        # Warm cache with valid P.{u, v} = P.{u, v}
        b.add_thm(
            b.name_str(0, "warm_uv"),
            [u_n, v_n],
            b.apps(eq_m, [smax, p_uv, p_uv]),
            b.apps(refl_m, [smax, p_uv]),
        )
        # Attempt invalid P.{u, v} = P.{v, u}
        b.add_thm(
            b.name_str(0, "bad_swap_uv_vu"),
            [u_n, v_n],
            b.apps(eq_m, [smax, p_uv, p_vu]),
            b.apps(refl_m, [smax, p_uv]),
        )
        return b.finish()

    out.append(
        TestCase(
            id="cache_swapped_level_params_reject",
            category=cat,
            expected="reject",
            origin="adversarial-audit/cache-isolation",
            spec_rule="Level substitution caches must distinguish PolyTy.{u, v} from PolyTy.{v, u}",
            description="Warms session cache on PolyTy.{u, v} = PolyTy.{u, v}, then attempts PolyTy.{u, v} = PolyTy.{v, u} via Eq.refl.",
            build=_cache_swapped_level_params_reject,
            tags=("cache", "universe", "soundness"),
        )
    )

    # 13.3: Swapped universe parameters positive control (accept)
    def _cache_swapped_level_params_ok() -> str:
        b = ExportBuilder()
        p = b.emit_eq_and_nat()
        u_n = b.name_str(0, "u")
        v_n = b.name_str(0, "v")
        lu = b.level_param(u_n)
        lv = b.level_param(v_n)
        lmax = b.level_max(lu, lv)
        lmax1 = b.level_succ(lmax)
        smax = b.sort(lmax)
        p_n = b.name_str(0, "PolyTy")
        b.add_axiom(p_n, [u_n, v_n], smax)
        p_uv = b.cnst(p_n, [lu, lv])
        p_vu = b.cnst(p_n, [lv, lu])
        eq_m = b.cnst(p.eq_n, [lmax1])
        refl_m = b.cnst(p.eq_refl_n, [lmax1])
        b.add_thm(
            b.name_str(0, "ok_uv"),
            [u_n, v_n],
            b.apps(eq_m, [smax, p_uv, p_uv]),
            b.apps(refl_m, [smax, p_uv]),
        )
        b.add_thm(
            b.name_str(0, "ok_vu"),
            [v_n, u_n],
            b.apps(eq_m, [smax, p_vu, p_vu]),
            b.apps(refl_m, [smax, p_vu]),
        )
        return b.finish()

    out.append(
        TestCase(
            id="cache_swapped_level_params_ok",
            category=cat,
            expected="accept",
            origin="adversarial-audit/cache-isolation",
            spec_rule="Valid declarations with swapped universe parameter lists [u, v] and [v, u] must both be accepted",
            description="Positive control reusing PolyTy across [u, v] and [v, u] declarations.",
            build=_cache_swapped_level_params_ok,
            tags=("cache", "universe"),
        )
    )

    # 13.4: Safety-mode memo leak (unsafe def -> safe def reusing same ie)
    def _cache_safety_mode_leak() -> str:
        b = ExportBuilder()
        l1 = b.level_succ(0)
        type0 = b.sort(l1)
        a_n = b.name_str(0, "A")
        u_ax_n = b.name_str(0, "unsafeAx")
        b.add_axiom(a_n, [], type0, is_unsafe=False)
        ac = b.cnst(a_n)
        b.add_axiom(u_ax_n, [], ac, is_unsafe=True)
        u_val = b.cnst(u_ax_n)
        # Decl 1: unsafe def using unsafeAx (warms check memo for u_val!)
        b.add_def(b.name_str(0, "unsafe_wrapper"), [], ac, u_val, safety="unsafe")
        # Decl 2: safe def reusing exact same u_val ie node (MUST REJECT!)
        b.add_def(b.name_str(0, "safe_leak"), [], ac, u_val, safety="safe")
        return b.finish()

    out.append(
        TestCase(
            id="cache_safety_mode_leak_reject",
            category=cat,
            expected="reject",
            origin="adversarial-audit/cache-isolation",
            spec_rule="Memoized type checks from an unsafe declaration must NOT be reused when checking a safe declaration",
            description="Decl 1 (unsafe) checks unsafeAx; Decl 2 (safe) reuses the exact same ie node.",
            build=_cache_safety_mode_leak,
            tags=("cache", "safety", "soundness"),
        )
    )

    # 13.5: Opaque vs def sharing identical body ie
    def _cache_opaque_vs_def_isolation() -> str:
        b = ExportBuilder()
        p = b.emit_eq_and_nat()
        a_n = b.name_str(0, "A")
        a0_n = b.name_str(0, "a0")
        b.add_axiom(a_n, [], p.type0)
        ac = b.cnst(a_n)
        b.add_axiom(a0_n, [], ac)
        a0 = b.cnst(a0_n)
        d_n = b.name_str(0, "defA")
        o_n = b.name_str(0, "opqA")
        b.add_def(d_n, [], ac, a0, hints="abbrev")
        b.add_opaque(o_n, [], ac, a0)
        eq1 = b.cnst(p.eq_n, [p.l1])
        refl1 = b.cnst(p.eq_refl_n, [p.l1])
        # Warm def_eq on defA = a0
        b.add_thm(
            b.name_str(0, "ok_def"),
            [],
            b.apps(eq1, [ac, b.cnst(d_n), a0]),
            b.apps(refl1, [ac, a0]),
        )
        # Attempt opqA = a0 via Eq.refl (MUST REJECT!)
        b.add_thm(
            b.name_str(0, "bad_opaque"),
            [],
            b.apps(eq1, [ac, b.cnst(o_n), a0]),
            b.apps(refl1, [ac, a0]),
        )
        return b.finish()

    out.append(
        TestCase(
            id="cache_opaque_vs_def_isolation_reject",
            category=cat,
            expected="reject",
            origin="adversarial-audit/cache-isolation",
            spec_rule="Opaque constants must never unfold even when sharing the exact same body ie as an earlier reducible def",
            description="Declares defA := a0 and opaque opqA := a0 with shared body ie, then attempts Eq A opqA a0 via Eq.refl.",
            build=_cache_opaque_vs_def_isolation,
            tags=("cache", "opacity", "soundness"),
        )
    )

    return out


# ===========================================================================
# Category 14: Binder Scope, infer-Only Dual Paths, Escaping Let, bvar >= 64, MData
# ===========================================================================


def cat_14_binder_scope_infer_paths() -> List[TestCase]:
    cat = "14-binder-scope-infer-paths"
    out: List[TestCase] = []

    # 14.1: infer-only (type_of(Pi)) FVar aliasing via proof_irrel (Issue #10 class)
    def _infer_pi_proof_irrel_fvar_alias() -> str:
        b = ExportBuilder()
        p = b.emit_eq_and_nat()
        a_n = b.name_str(0, "A")
        b.add_axiom(a_n, [], p.type0)
        ac = b.cnst(a_n)
        eq1 = b.cnst(p.eq_n, [p.l1])
        eq0 = b.cnst(p.eq_n, [0])
        refl0 = b.cnst(p.eq_refl_n, [0])
        nx, ny = b.name_str(0, "x"), b.name_str(0, "y")
        # P1 : Prop := ∀ (x : A) (y : A), Eq A x y
        # P2 : Prop := ∀ (x : A) (y : A), Eq A x x
        p1_ty = b.forall_e(nx, ac, b.forall_e(ny, ac, b.apps(eq1, [ac, b.bvar(1), b.bvar(0)])))
        p2_ty = b.forall_e(nx, ac, b.forall_e(ny, ac, b.apps(eq1, [ac, b.bvar(1), b.bvar(1)])))
        h1_n = b.name_str(0, "h1")
        h2_n = b.name_str(0, "h2")
        b.add_axiom(h1_n, [], p1_ty)
        b.add_axiom(h2_n, [], p2_ty)
        # Force proof_irrel -> is_prop(type_of(h1)) -> type_of(Pi(x:A, Pi(y:A, Eq A x y)))
        # and def_eq(P1, P2) by attempting Eq P1 h1 h2 via Eq.refl!
        b.add_thm(
            b.name_str(0, "bad_infer_pi_alias"),
            [],
            b.apps(eq0, [p1_ty, b.cnst(h1_n), b.cnst(h2_n)]),
            b.apps(refl0, [p1_ty, b.cnst(h1_n)]),
        )
        return b.finish()

    out.append(
        TestCase(
            id="infer_pi_proof_irrel_fvar_alias_reject",
            category=cat,
            expected="reject",
            origin="adversarial-audit/issue-10-class",
            spec_rule="type_of(Pi) in infer-only mode (triggered via proof_irrel/is_prop) must keep outer binder FVar in scope while checking inner identical-domain binders",
            description="Triggers type_of(Pi) on nested identical-domain dependent Pis via proof_irrel comparing h1 : (∀ x y, x = y) against h2 : (∀ x y, x = x).",
            build=_infer_pi_proof_irrel_fvar_alias,
            tags=("binder-scope", "infer-only", "proof-irrel", "soundness"),
        )
    )

    # 14.2: Dependent Pi distinct binders (reject)
    def _dep_pi_distinct_binders_reject() -> str:
        b = ExportBuilder()
        p = b.emit_eq_and_nat()
        a_n = b.name_str(0, "A")
        b.add_axiom(a_n, [], p.type0)
        ac = b.cnst(a_n)
        eq1 = b.cnst(p.eq_n, [p.l1])
        refl1 = b.cnst(p.eq_refl_n, [p.l1])
        nx, ny = b.name_str(0, "x"), b.name_str(0, "y")
        ty = b.forall_e(nx, ac, b.forall_e(ny, ac, b.apps(eq1, [ac, b.bvar(1), b.bvar(0)])))
        val = b.lam(nx, ac, b.lam(ny, ac, b.apps(refl1, [ac, b.bvar(1)])))
        b.add_thm(b.name_str(0, "bad_eq_xy"), [], ty, val)
        return b.finish()

    out.append(
        TestCase(
            id="dep_pi_distinct_binders_reject",
            category=cat,
            expected="reject",
            origin="adversarial-audit/binder-scope",
            spec_rule="Distinct binders x, y of identical type A must not alias in dependent Pi/Lam checking",
            description="Attempts to prove ∀ (x y : A), Eq A x y using fun x y => Eq.refl A x.",
            build=_dep_pi_distinct_binders_reject,
            tags=("binder-scope", "soundness"),
        )
    )

    # 14.3: Dependent Pi distinct binders positive control (accept)
    def _dep_pi_distinct_binders_ok() -> str:
        b = ExportBuilder()
        p = b.emit_eq_and_nat()
        a_n = b.name_str(0, "A")
        b.add_axiom(a_n, [], p.type0)
        ac = b.cnst(a_n)
        eq1 = b.cnst(p.eq_n, [p.l1])
        refl1 = b.cnst(p.eq_refl_n, [p.l1])
        nx, ny = b.name_str(0, "x"), b.name_str(0, "y")
        ty = b.forall_e(nx, ac, b.forall_e(ny, ac, b.apps(eq1, [ac, b.bvar(1), b.bvar(1)])))
        val = b.lam(nx, ac, b.lam(ny, ac, b.apps(refl1, [ac, b.bvar(1)])))
        b.add_thm(b.name_str(0, "ok_eq_xx"), [], ty, val)
        return b.finish()

    out.append(
        TestCase(
            id="dep_pi_distinct_binders_ok",
            category=cat,
            expected="accept",
            origin="adversarial-audit/binder-scope",
            spec_rule="Positive control for nested identical-domain dependent Pi/Lam checking",
            description="Proves ∀ (x y : A), Eq A x x via fun x y => Eq.refl A x.",
            build=_dep_pi_distinct_binders_ok,
            tags=("binder-scope",),
        )
    )

    # 14.4: Escaping let-bound FVar in inferred body type (accept)
    def _let_escaping_fvar_ok() -> str:
        b = ExportBuilder()
        p = b.emit_eq_and_nat()
        a_n = b.name_str(0, "A")
        b.add_axiom(a_n, [], p.type0)
        ac = b.cnst(a_n)
        eq1 = b.cnst(p.eq_n, [p.l1])
        refl1 = b.cnst(p.eq_refl_n, [p.l1])
        na, nx = b.name_str(0, "a"), b.name_str(0, "x")
        ty = b.forall_e(na, ac, b.apps(eq1, [ac, b.bvar(0), b.bvar(0)]))
        val = b.lam(na, ac, b.let_e(nx, ac, b.bvar(0), b.apps(refl1, [ac, b.bvar(0)]), non_dep=False))
        b.add_thm(b.name_str(0, "let_escape_ok"), [], ty, val)
        return b.finish()

    out.append(
        TestCase(
            id="let_escaping_fvar_in_type_ok",
            category=cat,
            expected="accept",
            origin="adversarial-audit/binder-scope",
            spec_rule="A let-bound local variable referenced in the body's inferred type must zeta-reduce cleanly when leaving the let scope",
            description="Checks fun (a : A) => let x : A := a; Eq.refl A x against ∀ a : A, Eq A a a.",
            build=_let_escaping_fvar_ok,
            tags=("let", "binder-scope"),
        )
    )

    # 14.5: letE with nondep=true still zeta-reduces in kernel (accept)
    def _let_nondep_true_zeta_ok() -> str:
        b = ExportBuilder()
        p = b.emit_eq_and_nat()
        a_n, a0_n = b.name_str(0, "A"), b.name_str(0, "a0")
        b.add_axiom(a_n, [], p.type0)
        ac = b.cnst(a_n)
        b.add_axiom(a0_n, [], ac)
        a0 = b.cnst(a0_n)
        nx = b.name_str(0, "x")
        eq1 = b.cnst(p.eq_n, [p.l1])
        refl1 = b.cnst(p.eq_refl_n, [p.l1])
        let_term = b.let_e(nx, ac, a0, b.bvar(0), non_dep=True)
        b.add_thm(
            b.name_str(0, "let_nondep_ok"),
            [],
            b.apps(eq1, [ac, let_term, a0]),
            b.apps(refl1, [ac, a0]),
        )
        return b.finish()

    out.append(
        TestCase(
            id="let_nondep_true_zeta_ok",
            category=cat,
            expected="accept",
            origin="adversarial-audit/binder-scope",
            spec_rule="letE with nondep=true must still zeta-reduce in kernel definitional equality",
            description="Checks Eq A (have x : A := a0; x) a0 via Eq.refl.",
            build=_let_nondep_true_zeta_ok,
            tags=("let", "zeta"),
        )
    )

    # 14.6: Wide binder chain crossing 64-bit support-mask boundary (accept)
    def _wide_bvar_70_ok() -> str:
        b = ExportBuilder()
        l1 = b.level_succ(0)
        type0 = b.sort(l1)
        a_n = b.name_str(0, "A")
        b.add_axiom(a_n, [], type0)
        ac = b.cnst(a_n)
        nx = b.name_str(0, "x")
        ty = ac
        val = b.bvar(69)
        for _ in range(70):
            ty = b.forall_e(nx, ac, ty)
            val = b.lam(nx, ac, val)
        b.add_def(b.name_str(0, "wide70_ok"), [], ty, val)
        return b.finish()

    out.append(
        TestCase(
            id="wide_bvar_70_ok",
            category=cat,
            expected="accept",
            origin="adversarial-audit/bitmask-boundary",
            spec_rule="Binders beyond 64-bit support masks (bvar 69) must be tracked accurately",
            description="70 nested binders returning bvar 69 of type A.",
            build=_wide_bvar_70_ok,
            tags=("bvar", "bitmask"),
        )
    )

    # 14.7: Wide binder chain crossing 64-bit support-mask boundary (reject)
    def _wide_bvar_70_mismatch_reject() -> str:
        b = ExportBuilder()
        l1 = b.level_succ(0)
        type0 = b.sort(l1)
        a_n, b_n = b.name_str(0, "A"), b.name_str(0, "B")
        b.add_axiom(a_n, [], type0)
        b.add_axiom(b_n, [], type0)
        ac, bc = b.cnst(a_n), b.cnst(b_n)
        nx = b.name_str(0, "x")
        ty = ac
        val = b.bvar(68)  # B, not A (which is bvar 69)!
        for _ in range(69):
            ty = b.forall_e(nx, bc, ty)
            val = b.lam(nx, bc, val)
        ty = b.forall_e(nx, ac, ty)
        val = b.lam(nx, ac, val)
        b.add_def(b.name_str(0, "wide70_bad"), [], ty, val)
        return b.finish()

    out.append(
        TestCase(
            id="wide_bvar_70_mismatch_reject",
            category=cat,
            expected="reject",
            origin="adversarial-audit/bitmask-boundary",
            spec_rule="Type checking beyond 64-bit binder bitmasks must distinguish bvar 68 (B) from bvar 69 (A)",
            description="70 nested binders (outer A, inner 69 B) returning bvar 68 where return type is A.",
            build=_wide_bvar_70_mismatch_reject,
            tags=("bvar", "bitmask", "soundness"),
        )
    )

    # 14.8: Pervasive MData wrapping every syntactic position (accept)
    def _mdata_wrapped_everywhere_ok() -> str:
        b = ExportBuilder()
        p = b.emit_eq_and_nat()
        a_n, a0_n = b.name_str(0, "A"), b.name_str(0, "a0")
        b.add_axiom(a_n, [], b.mdata(p.type0))
        ac = b.cnst(a_n)
        b.add_axiom(a0_n, [], b.mdata(ac))
        a0 = b.cnst(a0_n)
        nx = b.name_str(0, "x")
        eq1 = b.cnst(p.eq_n, [p.l1])
        refl1 = b.cnst(p.eq_refl_n, [p.l1])
        # Wrap Lam inside MData at App head, Let inside MData, Const inside MData
        id_lam = b.mdata(b.lam(nx, b.mdata(ac), b.mdata(b.bvar(0))))
        app_md = b.mdata(b.app(id_lam, b.mdata(a0)))
        let_md = b.mdata(b.let_e(nx, b.mdata(ac), b.mdata(app_md), b.mdata(b.bvar(0))))
        b.add_thm(
            b.name_str(0, "mdata_everywhere_ok"),
            [],
            b.mdata(b.apps(eq1, [b.mdata(ac), let_md, b.mdata(a0)])),
            b.mdata(b.apps(refl1, [b.mdata(ac), b.mdata(a0)])),
        )
        return b.finish()

    out.append(
        TestCase(
            id="mdata_wrapped_everywhere_ok",
            category=cat,
            expected="accept",
            origin="adversarial-audit/mdata-transparency",
            spec_rule="MData must be peeled transparently at every syntactic position (Sort, Pi, Lam head of App, Let, Const)",
            description="Wraps every subexpression of a beta/zeta Eq.refl proof in MData nodes.",
            build=_mdata_wrapped_everywhere_ok,
            tags=("mdata", "beta", "zeta"),
        )
    )

    # 14.9: Pervasive MData wrapping an ill-typed mismatch (reject)
    def _mdata_wrapped_mismatch_reject() -> str:
        b = ExportBuilder()
        p = b.emit_eq_and_nat()
        a_n, a0_n, a1_n = b.name_str(0, "A"), b.name_str(0, "a0"), b.name_str(0, "a1")
        b.add_axiom(a_n, [], p.type0)
        ac = b.cnst(a_n)
        b.add_axiom(a0_n, [], ac)
        b.add_axiom(a1_n, [], ac)
        a0, a1 = b.cnst(a0_n), b.cnst(a1_n)
        nx = b.name_str(0, "x")
        eq1 = b.cnst(p.eq_n, [p.l1])
        refl1 = b.cnst(p.eq_refl_n, [p.l1])
        id_lam = b.mdata(b.lam(nx, b.mdata(ac), b.mdata(b.bvar(0))))
        b.add_thm(
            b.name_str(0, "mdata_everywhere_bad"),
            [],
            b.mdata(b.apps(eq1, [b.mdata(ac), b.mdata(b.app(id_lam, b.mdata(a0))), b.mdata(a1)])),
            b.mdata(b.apps(refl1, [b.mdata(ac), b.mdata(a0)])),
        )
        return b.finish()

    out.append(
        TestCase(
            id="mdata_wrapped_mismatch_reject",
            category=cat,
            expected="reject",
            origin="adversarial-audit/mdata-transparency",
            spec_rule="MData transparency must still reject unequal terms a0 != a1",
            description="Attempts Eq A (MData((fun x => x) a0)) (MData a1) via Eq.refl.",
            build=_mdata_wrapped_mismatch_reject,
            tags=("mdata", "soundness"),
        )
    )

    return out


# ===========================================================================
# Category 15: Fast-Path & Optimization Traps
# ===========================================================================


def cat_15_fastpath_opt_traps() -> List[TestCase]:
    cat = "15-fastpath-opt-traps"
    out: List[TestCase] = []

    # 15.1: K-recursor MUST NOT fire when index equality is FALSE (h : Eq Bool true false)
    def _k_rec_false_index_eq_reject() -> str:
        b = ExportBuilder()
        p = b.emit_eq_and_nat()
        bp = b.emit_bool(p)
        h_n = b.name_str(0, "hFalseEq")
        eq1 = b.cnst(p.eq_n, [p.l1])
        refl1 = b.cnst(p.eq_refl_n, [p.l1])
        # axiom hFalseEq : Eq Bool Bool.true Bool.false
        b.add_axiom(h_n, [], b.apps(eq1, [bp.bool_c, bp.true_c, bp.false_c]))
        # Eq.rec.{1, 1} Bool Bool.true (fun _ _ => Nat) 0 Bool.false hFalseEq
        nx, nh = b.name_str(0, "x"), b.name_str(0, "h")
        motive = b.lam(
            nx,
            bp.bool_c,
            b.lam(nh, b.apps(eq1, [bp.bool_c, bp.true_c, b.bvar(0)]), p.nat_c),
        )
        eq_rec_11 = b.cnst(p.eq_rec_n, [p.l1, p.l1])
        rec_app = b.apps(
            eq_rec_11,
            [bp.bool_c, bp.true_c, motive, p.nat_zero_c, bp.false_c, b.cnst(h_n)],
        )
        # If K fires without checking def_eq(Bool.true, Bool.false), rec_app reduces to 0!
        b.add_thm(
            b.name_str(0, "bad_k_false_idx"),
            [],
            b.apps(eq1, [p.nat_c, rec_app, p.nat_zero_c]),
            b.apps(refl1, [p.nat_c, p.nat_zero_c]),
        )
        return b.finish()

    out.append(
        TestCase(
            id="k_rec_false_index_eq_reject",
            category=cat,
            expected="reject",
            origin="adversarial-audit/k-reduction",
            spec_rule="K-reduction on Eq.rec must verify index definitional equality (lhs =?= rhs) before reducing",
            description="Given axiom h : Eq Bool true false, attempts Eq Nat (Eq.rec ... h) 0 via Eq.refl; must reject since true != false.",
            build=_k_rec_false_index_eq_reject,
            tags=("recursor", "k-reduction", "soundness"),
        )
    )

    # 15.2: Unused-arg elision with dependent binder domain (relevant_args trap)
    def _unused_arg_dep_domain_partial_reject() -> str:
        b = ExportBuilder()
        p = b.emit_eq_and_nat()
        a_n, c_n, b_n, b0_n = (
            b.name_str(0, "A"),
            b.name_str(0, "C"),
            b.name_str(0, "B"),
            b.name_str(0, "b0"),
        )
        b.add_axiom(a_n, [], p.type0)
        b.add_axiom(c_n, [], p.type0)
        b.add_axiom(b_n, [], p.type0)
        ac, cc, bc = b.cnst(a_n), b.cnst(c_n), b.cnst(b_n)
        b.add_axiom(b0_n, [], bc)
        b0c = b.cnst(b0_n)
        nT, nx = b.name_str(0, "T"), b.name_str(0, "x")
        f_n = b.name_str(0, "fDep")
        # def fDep (T : Type) (x : T) : B := b0
        f_ty = b.forall_e(nT, p.type0, b.forall_e(nx, b.bvar(0), bc))
        f_val = b.lam(nT, p.type0, b.lam(nx, b.bvar(0), b0c))
        b.add_def(f_n, [], f_ty, f_val, hints="abbrev")
        fc = b.cnst(f_n)
        arr_ab = b.forall_e(nx, ac, bc)
        eq1 = b.cnst(p.eq_n, [p.l1])
        refl1 = b.cnst(p.eq_refl_n, [p.l1])
        # fDep A : A -> B, fDep C : C -> B; body never uses T, but domain of x depends on T!
        b.add_thm(
            b.name_str(0, "bad_unused_arg_partial"),
            [],
            b.apps(eq1, [arr_ab, b.app(fc, ac), b.app(fc, cc)]),
            b.apps(refl1, [arr_ab, b.app(fc, ac)]),
        )
        return b.finish()

    out.append(
        TestCase(
            id="unused_arg_dep_domain_partial_reject",
            category=cat,
            expected="reject",
            origin="adversarial-audit/relevant-args",
            spec_rule="Unused-argument elision in def_eq_app must not equate partial applications whose remaining binder domain depends on the unused argument",
            description="def fDep (T : Type) (x : T) : B := b0; attempts Eq (A -> B) (fDep A) (fDep C) via Eq.refl.",
            build=_unused_arg_dep_domain_partial_reject,
            tags=("relevant-args", "defeq", "soundness"),
        )
    )

    # 15.3: Polymorphic Prop structure projecting a non-Prop field (Issue #11 / Proj class)
    def _poly_prop_proj_at_zero_reject() -> str:
        b = ExportBuilder()
        p = b.emit_eq_and_nat()
        u_n = b.name_str(0, "u")
        lu = b.level_param(u_n)
        su = b.sort(lu)
        # Wrap.{u} (α : Sort u) : Prop | mk (x : α) : Wrap.{u} α
        w_n = b.name_str(0, "Wrap")
        mk_n = b.name_str(w_n, "mk")
        rec_n = b.name_str(w_n, "rec")
        na, nx, nm, nmk, nt = (
            b.name_str(0, "a"),
            b.name_str(0, "x"),
            b.name_str(0, "motive"),
            b.name_str(0, "mk"),
            b.name_str(0, "t"),
        )
        wc = b.cnst(w_n, [lu])
        mkc = b.cnst(mk_n, [lu])
        w_ty = b.forall_e(na, su, p.prop)
        mk_ty = b.forall_e(na, su, b.forall_e(nx, b.bvar(0), b.app(wc, b.bvar(1))))
        motive_ty = b.forall_e(nt, b.app(wc, b.bvar(0)), p.prop)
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
                    b.forall_e(nt, b.app(wc, b.bvar(2)), b.app(b.bvar(2), b.bvar(0))),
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
                    "name": w_n,
                    "levelParams": [u_n],
                    "type": w_ty,
                    "numParams": 1,
                    "numIndices": 0,
                    "all": [w_n],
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
                    "induct": w_n,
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
                    "all": [w_n],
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
        # Try to project field 0 out of Wrap.{1} Nat : Prop -> Nat (illegal Prop-to-Type projection!)
        w_nat = b.app(b.cnst(w_n, [p.l1]), p.nat_c)
        b.add_def(
            b.name_str(0, "bad_poly_prop_proj"),
            [],
            b.forall_e(nt, w_nat, p.nat_c),
            b.lam(nt, w_nat, b.proj(w_n, 0, b.bvar(0))),
        )
        return b.finish()

    out.append(
        TestCase(
            id="poly_prop_proj_at_zero_reject",
            category=cat,
            expected="reject",
            origin="adversarial-audit/prop-proj",
            spec_rule="Projecting a non-Prop field from a universe-polymorphic Prop structure Wrap.{1} Nat must be rejected",
            description="Declares Wrap.{u} (a : Sort u) : Prop | mk (x : a), then attempts Proj Wrap 0 at u := 1 (Nat).",
            build=_poly_prop_proj_at_zero_reject,
            tags=("projection", "prop", "universe", "soundness"),
        )
    )

    # 15.4: Over-applied Quot.lift (function-valued target beta = A -> A) (accept)
    def _quot_lift_overapplied(mismatch: bool) -> str:
        b = ExportBuilder()
        p = b.emit_eq_and_nat()
        q = b.emit_quot_prelude(p)
        a_n, a0_n, a1_n = b.name_str(0, "A"), b.name_str(0, "a0"), b.name_str(0, "a1")
        b.add_axiom(a_n, [], p.type0)
        ac = b.cnst(a_n)
        b.add_axiom(a0_n, [], ac)
        b.add_axiom(a1_n, [], ac)
        a0, a1 = b.cnst(a0_n), b.cnst(a1_n)
        nx, ny, nh = b.name_str(0, "x"), b.name_str(0, "y"), b.name_str(0, "h")
        eq1 = b.cnst(p.eq_n, [p.l1])
        refl1 = b.cnst(p.eq_refl_n, [p.l1])
        # Relation r := Eq A
        rel = b.lam(nx, ac, b.lam(ny, ac, b.apps(eq1, [ac, b.bvar(1), b.bvar(0)])))
        # Target beta := A -> A
        arr_aa = b.forall_e(nx, ac, ac)
        # f : A -> (A -> A) := fun _ y => y
        f_fn = b.lam(nx, ac, b.lam(ny, ac, b.bvar(0)))
        # proof : ∀ x y, Eq A x y -> Eq (A -> A) (f x) (f y) := fun _ _ _ => Eq.refl (A -> A) (fun y => y)
        id_a = b.lam(ny, ac, b.bvar(0))
        h_pf = b.lam(
            nx,
            ac,
            b.lam(
                ny,
                ac,
                b.lam(
                    nh,
                    b.apps(eq1, [ac, b.bvar(1), b.bvar(0)]),
                    b.apps(refl1, [arr_aa, id_a]),
                ),
            ),
        )
        mk_a0 = b.apps(b.cnst(q["quot_mk_n"], [p.l1]), [ac, rel, a0])
        # Over-apply Quot.lift with extra argument a1:
        # Quot.lift A rel (A -> A) f h_pf (Quot.mk A rel a0) a1  -->  (fun y => y) a1  -->  a1
        lift_over = b.apps(
            b.cnst(q["quot_lift_n"], [p.l1, p.l1]),
            [ac, rel, arr_aa, f_fn, h_pf, mk_a0, a1],
        )
        rhs = a0 if mismatch else a1
        name = "quot_overapp_bad" if mismatch else "quot_overapp_ok"
        b.add_thm(
            b.name_str(0, name),
            [],
            b.apps(eq1, [ac, lift_over, rhs]),
            b.apps(refl1, [ac, rhs]),
        )
        return b.finish()

    out.append(
        TestCase(
            id="quot_lift_overapplied_ok",
            category=cat,
            expected="accept",
            origin="adversarial-audit/quot-overapplied",
            spec_rule="Quot.lift reduction must preserve and apply trailing spine arguments beyond the major premise",
            description="Applies Quot.lift (target A -> A) to Quot.mk a0 plus trailing argument a1, verifying reduction to a1.",
            build=lambda: _quot_lift_overapplied(False),
            tags=("quotient", "reduction"),
        )
    )
    out.append(
        TestCase(
            id="quot_lift_overapplied_mismatch_reject",
            category=cat,
            expected="reject",
            origin="adversarial-audit/quot-overapplied",
            spec_rule="Over-applied Quot.lift reducing to a1 must not equate with a0",
            description="Applies Quot.lift (target A -> A) to Quot.mk a0 plus trailing argument a1 and attempts Eq A ... a0.",
            build=lambda: _quot_lift_overapplied(True),
            tags=("quotient", "reduction", "soundness"),
        )
    )

    # 15.5 & 15.6: def_eq asymmetry for eta_struct (both LHS/RHS orientations)
    def _defeq_asymmetry_eta_struct(mismatch: bool) -> str:
        b = ExportBuilder()
        p = b.emit_eq_and_nat()
        pr = emit_pair_struct(b, p, name="SPair", in_prop=False)
        a_n, a0_n = b.name_str(0, "A"), b.name_str(0, "a0")
        b.add_axiom(a_n, [], p.type0)
        ac = b.cnst(a_n)
        b.add_axiom(a0_n, [], ac)
        a0 = b.cnst(a0_n)
        pair_aa = b.apps(pr["ind_c"], [ac, ac])
        x_n, y_n = b.name_str(0, "px"), b.name_str(0, "py")
        b.add_axiom(x_n, [], pair_aa)
        b.add_axiom(y_n, [], pair_aa)
        xc, yc = b.cnst(x_n), b.cnst(y_n)
        mk_c = pr["mk_c"]
        eta_x = b.apps(mk_c, [ac, ac, b.proj(pr["ind_n"], 0, xc), b.proj(pr["ind_n"], 1, xc)])
        eta_y = b.apps(mk_c, [ac, ac, b.proj(pr["ind_n"], 0, yc), b.proj(pr["ind_n"], 1, yc)])
        eq1 = b.cnst(p.eq_n, [p.l1])
        refl1 = b.cnst(p.eq_refl_n, [p.l1])
        if not mismatch:
            # Both orientations: x =?= mk x.0 x.1 AND mk x.0 x.1 =?= x
            b.add_thm(
                b.name_str(0, "eta_lr_ok"),
                [],
                b.apps(eq1, [pair_aa, xc, eta_x]),
                b.apps(refl1, [pair_aa, xc]),
            )
            b.add_thm(
                b.name_str(0, "eta_rl_ok"),
                [],
                b.apps(eq1, [pair_aa, eta_x, xc]),
                b.apps(refl1, [pair_aa, eta_x]),
            )
        else:
            # Mismatch in reversed orientation: mk y.0 y.1 =?= x (MUST REJECT!)
            b.add_thm(
                b.name_str(0, "eta_rl_bad"),
                [],
                b.apps(eq1, [pair_aa, eta_y, xc]),
                b.apps(refl1, [pair_aa, xc]),
            )
        return b.finish()

    out.append(
        TestCase(
            id="defeq_asymmetry_eta_struct_ok",
            category=cat,
            expected="accept",
            origin="adversarial-audit/defeq-symmetry",
            spec_rule="Structure eta must succeed in both LHS/RHS orientations (x =?= mk x.0 x.1 and mk x.0 x.1 =?= x)",
            description="Verifies SPair structure eta in both left-to-right and right-to-left orientations.",
            build=lambda: _defeq_asymmetry_eta_struct(False),
            tags=("eta", "symmetry"),
        )
    )
    out.append(
        TestCase(
            id="defeq_asymmetry_eta_struct_reject",
            category=cat,
            expected="reject",
            origin="adversarial-audit/defeq-symmetry",
            spec_rule="Structure eta must reject distinct variables (mk y.0 y.1 =?= x) in reversed orientation",
            description="Attempts Eq (SPair A A) (mk y.0 y.1) x via Eq.refl.",
            build=lambda: _defeq_asymmetry_eta_struct(True),
            tags=("eta", "symmetry", "soundness"),
        )
    )

    return out


# ===========================================================================
# Category 16: Sentinels, Name Encoding, BigNat Boundaries & Anti-Hash-Consing
# ===========================================================================


def cat_16_sentinels_names_boundaries() -> List[TestCase]:
    cat = "16-sentinels-names-boundaries"
    out: List[TestCase] = []

    # 16.1: Macro-scope names must remain distinct from base names
    def _macro_scope_name_distinct_reject() -> str:
        b = ExportBuilder()
        p = b.emit_eq_and_nat()
        a_n = b.name_str(0, "A")
        b.add_axiom(a_n, [], p.type0)
        ac = b.cnst(a_n)
        base_n = b.name_str(0, "foo")
        # foo._@.M._hyg.1
        hyg_n = b.name_num(b.name_str(b.name_str(b.name_str(base_n, "_@"), "M"), "_hyg"), 1)
        b.add_axiom(base_n, [], ac)
        b.add_axiom(hyg_n, [], ac)
        eq1 = b.cnst(p.eq_n, [p.l1])
        refl1 = b.cnst(p.eq_refl_n, [p.l1])
        b.add_thm(
            b.name_str(0, "bad_macro_scope_alias"),
            [],
            b.apps(eq1, [ac, b.cnst(base_n), b.cnst(hyg_n)]),
            b.apps(refl1, [ac, b.cnst(base_n)]),
        )
        return b.finish()

    out.append(
        TestCase(
            id="macro_scope_name_distinct_reject",
            category=cat,
            expected="reject",
            origin="adversarial-audit/name-encoding",
            spec_rule="Macro-scoped names (foo._@.M._hyg.1) must never alias their base name (foo)",
            description="Declares distinct axioms foo and foo._@.M._hyg.1 and attempts Eq A foo foo._@.M._hyg.1 via Eq.refl.",
            build=_macro_scope_name_distinct_reject,
            tags=("names", "sentinel", "soundness"),
        )
    )

    # 16.2 & 16.3: Numeric name boundaries (0, 1, 2^32, 2^63-1)
    def _num_name_u64_boundary(mismatch: bool) -> str:
        b = ExportBuilder()
        p = b.emit_eq_and_nat()
        a_n = b.name_str(0, "A")
        b.add_axiom(a_n, [], p.type0)
        ac = b.cnst(a_n)
        root = b.name_str(0, "NumNS")
        n0 = b.name_num(root, 0)
        n32 = b.name_num(root, 1 << 32)
        n63 = b.name_num(root, (1 << 63) - 1)
        b.add_axiom(n0, [], ac)
        b.add_axiom(n32, [], ac)
        b.add_axiom(n63, [], ac)
        eq1 = b.cnst(p.eq_n, [p.l1])
        refl1 = b.cnst(p.eq_refl_n, [p.l1])
        if not mismatch:
            b.add_thm(
                b.name_str(0, "num_name_ok"),
                [],
                b.apps(eq1, [ac, b.cnst(n63), b.cnst(n63)]),
                b.apps(refl1, [ac, b.cnst(n63)]),
            )
        else:
            # 0 vs 2^32 (catches u32 truncation of numeric name components!)
            b.add_thm(
                b.name_str(0, "num_name_trunc_bad"),
                [],
                b.apps(eq1, [ac, b.cnst(n0), b.cnst(n32)]),
                b.apps(refl1, [ac, b.cnst(n0)]),
            )
        return b.finish()

    out.append(
        TestCase(
            id="num_name_u64_boundary_ok",
            category=cat,
            expected="accept",
            origin="adversarial-audit/name-encoding",
            spec_rule="Numeric name components at 0, 2^32, and 2^63-1 must be accepted distinctly",
            description="Declares axioms with numeric name components 0, 2^32, and 2^63-1.",
            build=lambda: _num_name_u64_boundary(False),
            tags=("names", "boundary"),
        )
    )
    out.append(
        TestCase(
            id="num_name_distinct_reject",
            category=cat,
            expected="reject",
            origin="adversarial-audit/name-encoding",
            spec_rule="Numeric name components 0 and 2^32 must not collide under 32-bit truncation",
            description="Attempts Eq A NumNS.0 NumNS.4294967296 via Eq.refl.",
            build=lambda: _num_name_u64_boundary(True),
            tags=("names", "boundary", "soundness"),
        )
    )

    # 16.4 & 16.5: BigNat u64::MAX -> 2^64 boundary (NatSmall <-> NatBig transition & wraparound)
    def _bignat_u64_boundary(wrap_bad: bool) -> str:
        b = ExportBuilder()
        p = b.emit_eq_and_nat()
        eq1 = b.cnst(p.eq_n, [p.l1])
        refl1 = b.cnst(p.eq_refl_n, [p.l1])
        u64_max = b.nat_lit((1 << 64) - 1)
        pow64 = b.nat_lit(1 << 64)
        succ_max = b.app(p.nat_succ_c, u64_max)
        if not wrap_bad:
            b.add_thm(
                b.name_str(0, "bignat_u64_succ_ok"),
                [],
                b.apps(eq1, [p.nat_c, succ_max, pow64]),
                b.apps(refl1, [p.nat_c, pow64]),
            )
        else:
            # Catches u64 overflow wrapping 2^64 to 0!
            b.add_thm(
                b.name_str(0, "bignat_u64_wrap_bad"),
                [],
                b.apps(eq1, [p.nat_c, pow64, b.nat_lit(0)]),
                b.apps(refl1, [p.nat_c, b.nat_lit(0)]),
            )
        return b.finish()

    out.append(
        TestCase(
            id="bignat_u64_boundary_ok",
            category=cat,
            expected="accept",
            origin="adversarial-audit/bignat-boundary",
            spec_rule="Nat.succ (2^64 - 1) must be definitionally equal to 2^64 across the NatSmall/NatBig boundary",
            description="Verifies Nat.succ 18446744073709551615 = 18446744073709551616 via Eq.refl.",
            build=lambda: _bignat_u64_boundary(False),
            tags=("bignat", "boundary"),
        )
    )
    out.append(
        TestCase(
            id="bignat_u64_wrap_reject",
            category=cat,
            expected="reject",
            origin="adversarial-audit/bignat-boundary",
            spec_rule="2^64 must not wrap modulo 2^64 to 0",
            description="Attempts Eq Nat 18446744073709551616 0 via Eq.refl.",
            build=lambda: _bignat_u64_boundary(True),
            tags=("bignat", "boundary", "soundness"),
        )
    )

    # 16.6: Anti-hash-consing (duplicate structurally identical subexpressions under distinct ie IDs)
    def _anti_hashcons_dup_ie_ok() -> str:
        b = ExportBuilder()
        p = b.emit_eq_and_nat()
        a_n, a0_n = b.name_str(0, "A"), b.name_str(0, "a0")
        b.add_axiom(a_n, [], p.type0)
        ac = b.cnst(a_n)
        b.add_axiom(a0_n, [], ac)
        a0 = b.cnst(a0_n)
        nx = b.name_str(0, "x")
        eq1 = b.cnst(p.eq_n, [p.l1])
        refl1 = b.cnst(p.eq_refl_n, [p.l1])
        # Emit two distinct ie IDs for structurally identical `fun (x : A) => x`
        ie1 = b.next_expr
        b.next_expr += 1
        b.raw_line({"ie": ie1, "lam": {"name": nx, "type": ac, "body": b.bvar(0), "binderInfo": "default"}})
        ie2 = b.next_expr
        b.next_expr += 1
        b.raw_line({"ie": ie2, "lam": {"name": nx, "type": ac, "body": b.bvar(0), "binderInfo": "default"}})
        arr_aa = b.forall_e(nx, ac, ac)
        b.add_thm(
            b.name_str(0, "anti_hashcons_ok"),
            [],
            b.apps(eq1, [arr_aa, ie1, ie2]),
            b.apps(refl1, [arr_aa, ie1]),
        )
        return b.finish()

    out.append(
        TestCase(
            id="anti_hashcons_dup_ie_ok",
            category=cat,
            expected="accept",
            origin="adversarial-audit/anti-hashcons",
            spec_rule="Structurally identical expressions with distinct export ie IDs must be definitionally equal",
            description="Emits two distinct ie IDs for (fun x : A => x) and checks equality via Eq.refl.",
            build=_anti_hashcons_dup_ie_ok,
            tags=("hash-consing", "defeq"),
        )
    )

    return out
