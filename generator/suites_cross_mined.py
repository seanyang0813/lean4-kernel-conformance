"""Category 19 of the Lean 4 Kernel Conformance Suite:

19-cross-mined-live-arena-bugs — Generalization of real kernel soundness, completeness,
    and algorithmic complexity bugs discovered across independent Lean 4 kernel checkers:
    - Unit-eta cache isolation across inductive/scratch-store boundaries
    - Sampling-based Nat primitive certification bypass (`Nat.lor`, `Nat.land`)
    - Large `Nat.pow` bit-width & base `0`/`1` with `>= 2^64` exponents
    - Symbolic `Nat.add` / `Nat.succ` arbitrary-precision (`2^64`, `2^100`) offset normalization
    - Polynomial `max`-of-`imax` universe equality (`n = 30` reversed `imax` chains)
    - Constructor type beta-redex (`Lam` instead of syntactic `ForallE` telescope)
    - Local `let`-value leakage into shadowed `lam` binders
    - Dropped universe level argument on polymorphic structure constant / projection
"""

from __future__ import annotations

from typing import List

from .ndjson_builder import BasePrelude, ExportBuilder
from .suites_core import TestCase


def _emit_nat_pow(b: ExportBuilder, p: BasePrelude, mul_c: int) -> int:
    """Emit standard `Nat.pow a b := Nat.rec (fun _ => Nat) 1 (fun _ ih => Nat.mul ih a) b`."""
    x_n = b.name_str(0, "x")
    y_n = b.name_str(0, "y")
    ih_n = b.name_str(0, "ih")
    bv0, bv3 = b.bvar(0), b.bvar(3)
    nat_rec_1 = b.cnst(p.nat_rec_n, [p.l1])
    bin_ty = b.forall_e(x_n, p.nat_c, b.forall_e(y_n, p.nat_c, p.nat_c))
    mot = b.lam(x_n, p.nat_c, p.nat_c)
    one = b.app(p.nat_succ_c, p.nat_zero_c)
    pow_n = b.name_str(p.nat_n, "pow")
    pow_val = b.lam(
        x_n,
        p.nat_c,
        b.lam(
            y_n,
            p.nat_c,
            b.apps(
                nat_rec_1,
                [
                    mot,
                    one,
                    b.lam(x_n, p.nat_c, b.lam(ih_n, p.nat_c, b.apps(mul_c, [bv0, bv3]))),
                    bv0,
                ],
            ),
        ),
    )
    b.add_def(pow_n, [], bin_ty, pow_val, {"regular": 3})
    return b.cnst(pow_n)


def _emit_nat_ble(b: ExportBuilder, p: BasePrelude, bp) -> int:
    """Emit standard `Nat.ble : Nat -> Nat -> Bool` via nested `Nat.rec`."""
    x_n = b.name_str(0, "x")
    y_n = b.name_str(0, "y")
    ih_n = b.name_str(0, "ih")
    bv0, bv1, bv3 = b.bvar(0), b.bvar(1), b.bvar(3)
    nat_rec_1 = b.cnst(p.nat_rec_n, [p.l1])
    fn_ty = b.forall_e(y_n, p.nat_c, bp.bool_c)
    bin_ty = b.forall_e(x_n, p.nat_c, fn_ty)
    mot_outer = b.lam(x_n, p.nat_c, fn_ty)
    mot_inner = b.lam(y_n, p.nat_c, bp.bool_c)
    base = b.lam(y_n, p.nat_c, bp.true_c)
    step = b.lam(
        x_n,
        p.nat_c,
        b.lam(
            ih_n,
            fn_ty,
            b.lam(
                y_n,
                p.nat_c,
                b.apps(
                    nat_rec_1,
                    [
                        mot_inner,
                        bp.false_c,
                        b.lam(y_n, p.nat_c, b.lam(x_n, bp.bool_c, b.app(bv3, bv1))),
                        bv0,
                    ],
                ),
            ),
        ),
    )
    ble_n = b.name_str(p.nat_n, "ble")
    ble_val = b.lam(x_n, p.nat_c, b.apps(nat_rec_1, [mot_outer, base, step, bv0]))
    b.add_def(ble_n, [], bin_ty, ble_val, {"regular": 1})
    return b.cnst(ble_n)


def _emit_unit_ind(b: ExportBuilder, p: BasePrelude, name: str) -> tuple[int, int, int]:
    """Emit a 0-field non-recursive unit-like inductive `name : Type`."""
    u_n = b.name_str(0, "u")
    lu = b.level_param(u_n)
    su = b.sort(lu)
    ind_n = b.name_str(0, name)
    mk_n = b.name_str(ind_n, "mk")
    rec_n = b.name_str(ind_n, "rec")
    ind_c = b.cnst(ind_n)
    mk_c = b.cnst(mk_n)
    nm, nmk, nt = b.name_str(0, "motive"), b.name_str(0, "mk"), b.name_str(0, "t")
    motive_ty = b.forall_e(nt, ind_c, su)
    minor_ty = b.app(b.bvar(0), mk_c)
    rec_ty = b.forall_e(
        nm, motive_ty, b.forall_e(nmk, minor_ty, b.forall_e(nt, ind_c, b.app(b.bvar(2), b.bvar(0))))
    )
    rhs = b.lam(nm, motive_ty, b.lam(nmk, minor_ty, b.bvar(0)))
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
                "isRec": False,
                "isUnsafe": False,
                "isReflexive": False,
            }
        ],
        ctors=[
            {
                "name": mk_n,
                "levelParams": [],
                "type": ind_c,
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
                "numIndices": 0,
                "numMotives": 1,
                "numMinors": 1,
                "rules": [{"ctor": mk_n, "nfields": 0, "rhs": rhs}],
                "k": False,
            }
        ],
    )
    return ind_n, mk_n, ind_c


def cat_19_cross_mined_live_arena_bugs() -> List[TestCase]:
    cat = "19-cross-mined-live-arena-bugs"
    out: List[TestCase] = []

    # 19.1: unit-eta cache isolation across inductive checking
    def _unit_eta_cache_inductive() -> str:
        b = ExportBuilder()
        p = b.emit_eq_and_nat()
        bp = b.emit_bool(p)
        u_n, umk_n, uc = _emit_unit_ind(b, p, "MyUnit")
        # Declare a second inductive `Wrap` whose constructor takes `MyUnit`, exercising
        # unit-like detection during inductive checking in a scratch store, then attempt
        # to equate `Bool.true` and `Bool.false` via `Eq.refl`.
        lu_n = b.name_str(0, "u")
        lu = b.level_param(lu_n)
        su = b.sort(lu)
        w_n = b.name_str(0, "Wrap")
        wmk_n = b.name_str(w_n, "mk")
        wrec_n = b.name_str(w_n, "rec")
        wc = b.cnst(w_n)
        wmkc = b.cnst(wmk_n)
        nx, nm, nmk, nt = (
            b.name_str(0, "x"),
            b.name_str(0, "motive"),
            b.name_str(0, "mk"),
            b.name_str(0, "t"),
        )
        wmk_ty = b.forall_e(nx, uc, wc)
        mot_ty = b.forall_e(nt, wc, su)
        min_ty = b.forall_e(nx, uc, b.app(b.bvar(1), b.app(wmkc, b.bvar(0))))
        rec_ty = b.forall_e(
            nm, mot_ty, b.forall_e(nmk, min_ty, b.forall_e(nt, wc, b.app(b.bvar(2), b.bvar(0))))
        )
        rhs = b.lam(nm, mot_ty, b.lam(nmk, min_ty, b.lam(nx, uc, b.app(b.bvar(1), b.bvar(0)))))
        b.add_inductive(
            types=[
                {
                    "name": w_n,
                    "levelParams": [],
                    "type": p.type0,
                    "numParams": 0,
                    "numIndices": 0,
                    "all": [w_n],
                    "ctors": [wmk_n],
                    "numNested": 0,
                    "isRec": False,
                    "isUnsafe": False,
                    "isReflexive": False,
                }
            ],
            ctors=[
                {
                    "name": wmk_n,
                    "levelParams": [],
                    "type": wmk_ty,
                    "induct": w_n,
                    "cidx": 0,
                    "numParams": 0,
                    "numFields": 1,
                }
            ],
            recs=[
                {
                    "name": wrec_n,
                    "levelParams": [lu_n],
                    "type": rec_ty,
                    "all": [w_n],
                    "numParams": 0,
                    "numIndices": 0,
                    "numMotives": 1,
                    "numMinors": 1,
                    "rules": [{"ctor": wmk_n, "nfields": 1, "rhs": rhs}],
                    "k": False,
                }
            ],
        )
        # Attempt to trigger unit-eta on `Bool` (must NEVER be considered unit-like!)
        b.add_eq_check_thm(p, "true_eq_false_bad", bp.bool_c, bp.true_c, bp.false_c)
        return b.finish()

    out.append(
        TestCase(
            id="unit_eta_cache_inductive_reject",
            category=cat,
            expected="reject",
            origin="Cross-mined live Arena bug (unit-eta-cache-inductive)",
            spec_rule="Unit-like structure cache must be scoped per store/arena and never leak across inductive checks",
            description="Checks a unit-like inductive and dependent wrapper, then attempts Bool.true = Bool.false via Eq.refl",
            build=_unit_eta_cache_inductive,
            tags=("soundness", "cache-isolation", "unit-eta"),
        )
    )

    # 19.2 & 19.3: Forged Nat.lor / Nat.land matching small samples but diverging at 256
    def _forged_nat_bitwise_sampled(op_name: str, lhs_a: int, lhs_b: int, fake_rhs: int) -> str:
        b = ExportBuilder()
        p = b.emit_eq_and_nat()
        bp = b.emit_bool(p)
        ops = b.emit_nat_basic_ops(p)
        ble_c = _emit_nat_ble(b, p, bp)
        x_n, y_n = b.name_str(0, "x"), b.name_str(0, "y")
        bv0, bv1 = b.bvar(0), b.bvar(1)
        bin_ty = b.forall_e(x_n, p.nat_c, b.forall_e(y_n, p.nat_c, p.nat_c))
        bool_rec_1 = b.cnst(bp.rec_n, [p.l1])
        mot_nat = b.lam(x_n, bp.bool_c, p.nat_c)
        op_n = b.name_str(p.nat_n, op_name)
        # If `x <= 64`, return `x + y` (for lor) or `0` (for land); else return `999`!
        small_res = b.apps(ops.add_c, [bv1, bv0]) if op_name == "lor" else p.nat_zero_c
        op_val = b.lam(
            x_n,
            p.nat_c,
            b.lam(
                y_n,
                p.nat_c,
                b.apps(
                    bool_rec_1,
                    [mot_nat, b.nat_lit(999), small_res, b.apps(ble_c, [bv1, b.nat_lit(64)])],
                ),
            ),
        )
        b.add_def(op_n, [], bin_ty, op_val, {"regular": 2})
        op_c = b.cnst(op_n)
        # Actual value at (lhs_a, lhs_b) is 999, NOT fake_rhs!
        b.add_eq_check_thm(
            p,
            f"forged_nat_{op_name}_bad",
            p.nat_c,
            b.apps(op_c, [b.nat_lit(lhs_a), b.nat_lit(lhs_b)]),
            b.nat_lit(fake_rhs),
        )
        return b.finish()

    out.append(
        TestCase(
            id="bad_prelude_nat_lor_sampled_reject",
            category=cat,
            expected="reject",
            origin="Cross-mined live Arena bug (bad-prelude/nat-lor-sampled)",
            spec_rule="Nat.lor fast path must never be certified by finite input sampling",
            description="Forged Nat.lor diverges for x > 64; proving Nat.lor 256 1 = 257 via Eq.refl must be rejected",
            build=lambda: _forged_nat_bitwise_sampled("lor", 256, 1, 257),
            tags=("soundness", "bad-prelude", "nat-primitives"),
        )
    )
    out.append(
        TestCase(
            id="bad_prelude_nat_land_sampled_reject",
            category=cat,
            expected="reject",
            origin="Cross-mined live Arena bug (sibling of bad-prelude/nat-lor-sampled)",
            spec_rule="Nat.land fast path must never be certified by finite input sampling",
            description="Forged Nat.land diverges for x > 64; proving Nat.land 256 256 = 256 via Eq.refl must be rejected",
            build=lambda: _forged_nat_bitwise_sampled("land", 256, 256, 256),
            tags=("soundness", "bad-prelude", "nat-primitives"),
        )
    )

    # 19.4: Large Nat.pow computation (`2 ^ 4096 = (2 ^ 2048) * (2 ^ 2048)`)
    def _nat_pow_size_ok() -> str:
        b = ExportBuilder()
        p = b.emit_eq_and_nat()
        ops = b.emit_nat_basic_ops(p)
        pow_c = _emit_nat_pow(b, p, ops.mul_c)
        lhs = b.apps(pow_c, [b.nat_lit(2), b.nat_lit(4096)])
        half = b.apps(pow_c, [b.nat_lit(2), b.nat_lit(2048)])
        rhs = b.apps(ops.mul_c, [half, half])
        b.add_eq_check_thm(p, "nat_pow_4096_ok", p.nat_c, lhs, rhs)
        return b.finish()

    out.append(
        TestCase(
            id="nat_pow_size_ok",
            category=cat,
            expected="accept",
            origin="Cross-mined live Arena bug (bugs/nat-pow-size)",
            spec_rule="Nat.pow must support multi-kilobit arbitrary-precision powers of two",
            description="Verifies 2^4096 = 2^2048 * 2^2048 via Eq.refl",
            build=_nat_pow_size_ok,
            tags=("completeness", "bignat", "nat-pow"),
        )
    )

    # 19.5: Nat.pow with base 0 or 1 and exponent >= 2^64
    def _nat_pow_base_zero_one_ok() -> str:
        b = ExportBuilder()
        p = b.emit_eq_and_nat()
        ops = b.emit_nat_basic_ops(p)
        pow_c = _emit_nat_pow(b, p, ops.mul_c)
        huge = b.nat_lit(1 << 64)
        b.add_eq_check_thm(p, "nat_pow_zero_huge_ok", p.nat_c, b.apps(pow_c, [b.nat_lit(0), huge]), b.nat_lit(0))
        b.add_eq_check_thm(p, "nat_pow_one_huge_ok", p.nat_c, b.apps(pow_c, [b.nat_lit(1), huge]), b.nat_lit(1))
        return b.finish()

    out.append(
        TestCase(
            id="nat_pow_base_zero_one_ok",
            category=cat,
            expected="accept",
            origin="Cross-mined live Arena bug (other/nat-pow-base-zero-one)",
            spec_rule="0^(2^64) = 0 and 1^(2^64) = 1 must reduce without triggering exponent-overflow rejection",
            description="Verifies 0^(2^64) = 0 and 1^(2^64) = 1 via Eq.refl",
            build=_nat_pow_base_zero_one_ok,
            tags=("completeness", "bignat", "nat-pow", "lean-4.38"),
        )
    )

    # 19.6, 19.7, 19.8: Symbolic Nat.add arbitrary-precision offset normalization
    def _nat_lit_offset(k_big: int, k_minus: int, thm_name: str) -> str:
        b = ExportBuilder()
        p = b.emit_eq_and_nat()
        ops = b.emit_nat_basic_ops(p)
        x_n = b.name_str(0, "x")
        bv0 = b.bvar(0)
        eq_1 = b.cnst(p.eq_n, [p.l1])
        refl_1 = b.cnst(p.eq_refl_n, [p.l1])
        lhs = b.apps(ops.add_c, [bv0, b.nat_lit(k_big)])
        rhs = b.app(p.nat_succ_c, b.apps(ops.add_c, [bv0, b.nat_lit(k_minus)]))
        ty = b.forall_e(x_n, p.nat_c, b.apps(eq_1, [p.nat_c, lhs, rhs]))
        val = b.lam(x_n, p.nat_c, b.apps(refl_1, [p.nat_c, lhs]))
        b.add_thm(b.name_str(0, thm_name), [], ty, val)
        return b.finish()

    out.append(
        TestCase(
            id="nat_lit_offset_u64_ok",
            category=cat,
            expected="accept",
            origin="Cross-mined live Arena bug (other/nat-lit-offset)",
            spec_rule="Symbolic Nat.add x (k+1) must be defeq to Nat.succ (Nat.add x k) in O(1) for k >= 2^64 - 1",
            description="Verifies ∀ x : Nat, x + 2^64 = (x + (2^64 - 1)) + 1 via Eq.refl",
            build=lambda: _nat_lit_offset(1 << 64, (1 << 64) - 1, "nat_lit_offset_u64"),
            tags=("completeness", "perf", "nat-offset"),
        )
    )
    out.append(
        TestCase(
            id="nat_lit_offset_u128_ok",
            category=cat,
            expected="accept",
            origin="Generalization of other/nat-lit-offset beyond u64",
            spec_rule="Symbolic Nat.add offset normalization must handle arbitrary-precision BigNat offsets (e.g. 2^100)",
            description="Verifies ∀ x : Nat, x + 2^100 = (x + (2^100 - 1)) + 1 via Eq.refl",
            build=lambda: _nat_lit_offset(1 << 100, (1 << 100) - 1, "nat_lit_offset_u128"),
            tags=("completeness", "perf", "bignat", "nat-offset"),
        )
    )
    out.append(
        TestCase(
            id="nat_lit_offset_mismatch_reject",
            category=cat,
            expected="reject",
            origin="Soundness guard for symbolic Nat.add offset normalization",
            spec_rule="Symbolic Nat.add offset cancellation must reject off-by-one offsets",
            description="Attempts ∀ x : Nat, x + 2^64 = (x + (2^64 - 2)) + 1 via Eq.refl; must reject",
            build=lambda: _nat_lit_offset(1 << 64, (1 << 64) - 2, "nat_lit_offset_bad"),
            tags=("soundness", "nat-offset", "official-slow"),
        )
    )

    # 19.9 & 19.10: Polynomial max-of-imax universe equality (`n = 30`)
    def _level_max_imax(n: int, mismatch: bool) -> str:
        b = ExportBuilder()
        p = b.emit_eq_and_nat()
        u_names = [b.name_str(0, f"u{i}") for i in range(n + 1)]
        v_names = [b.name_str(0, f"v{i}") for i in range(n + 1)]
        params = u_names + v_names
        us = [b.level_param(un) for un in u_names]
        vs = [b.level_param(vn) for vn in v_names]
        terms = [b.level_imax(b.level_max(us[i], us[i + 1]), b.level_max(vs[i], vs[i + 1])) for i in range(n)]
        fwd = terms[0]
        for t in terms[1:]:
            fwd = b.level_max(fwd, t)
        rev = terms[-1]
        for t in reversed(terms[:-1]):
            rev = b.level_max(rev, t)
        if mismatch:
            w_n = b.name_str(0, "w")
            params.append(w_n)
            rev = b.level_max(rev, b.level_param(w_n))
        sfwd = b.sort(fwd)
        srev = b.sort(rev)
        su = b.level_succ(fwd)
        su2 = b.level_succ(su)
        eq_c = b.cnst(p.eq_n, [su2])
        refl_c = b.cnst(p.eq_refl_n, [su2])
        ty = b.apps(eq_c, [b.sort(su), sfwd, srev])
        val = b.apps(refl_c, [b.sort(su), sfwd])
        b.add_thm(b.name_str(0, "level_max_imax_thm"), params, ty, val)
        return b.finish()

    out.append(
        TestCase(
            id="level_max_imax_n50_ok",
            category=cat,
            expected="accept",
            origin="Cross-mined live Arena bug (perf/level-max-imax)",
            spec_rule="Associativity/commutativity of max over imax chains must be decided in polynomial time",
            description="Compares forward vs reversed max of 30 imax(max u_i u_{i+1}, max v_i v_{i+1}) terms",
            build=lambda: _level_max_imax(30, False),
            tags=("completeness", "perf", "universe-levels"),
        )
    )
    out.append(
        TestCase(
            id="level_max_imax_mismatch_reject",
            category=cat,
            expected="reject",
            origin="Soundness guard for polynomial max-of-imax universe comparison",
            spec_rule="Distinct max-of-imax universe expressions must be rejected",
            description="Compares forward max of 30 imax terms against reversed max with an extra universe param w",
            build=lambda: _level_max_imax(30, True),
            tags=("soundness", "universe-levels"),
        )
    )

    # 19.11: Constructor type is a beta-redex (lambda application) instead of syntactic ForallE telescope
    def _ctor_type_lambda_reject() -> str:
        b = ExportBuilder()
        p = b.emit_eq_and_nat()
        u_n = b.name_str(0, "u")
        lu = b.level_param(u_n)
        su = b.sort(lu)
        ind_n = b.name_str(0, "BadLam")
        mk_n = b.name_str(ind_n, "mk")
        rec_n = b.name_str(ind_n, "rec")
        ind_c = b.cnst(ind_n)
        mk_c = b.cnst(mk_n)
        nt, nm, nmk = b.name_str(0, "t"), b.name_str(0, "motive"), b.name_str(0, "mk")
        # Constructor type is a bare lambda `fun (t : Nat) => BadLam`, NOT a `Sort` / `ForallE`!
        bad_ctor_ty = b.lam(nt, p.nat_c, ind_c)
        mot_ty = b.forall_e(nt, ind_c, su)
        min_ty = b.app(b.bvar(0), mk_c)
        rec_ty = b.forall_e(
            nm, mot_ty, b.forall_e(nmk, min_ty, b.forall_e(nt, ind_c, b.app(b.bvar(2), b.bvar(0))))
        )
        rhs = b.lam(nm, mot_ty, b.lam(nmk, min_ty, b.bvar(0)))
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
                    "isRec": False,
                    "isUnsafe": False,
                    "isReflexive": False,
                }
            ],
            ctors=[
                {
                    "name": mk_n,
                    "levelParams": [],
                    "type": bad_ctor_ty,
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
                    "numIndices": 0,
                    "numMotives": 1,
                    "numMinors": 1,
                    "rules": [{"ctor": mk_n, "nfields": 0, "rhs": rhs}],
                    "k": False,
                }
            ],
        )
        return b.finish()

    out.append(
        TestCase(
            id="ctor_type_lambda_reject",
            category=cat,
            expected="reject",
            origin="Cross-mined live Arena bug (bugs/ctor-type-lambda)",
            spec_rule="Constructor types must be a Sort (ForallE telescope), never a bare lambda",
            description="Declares an inductive whose constructor type is `fun (t : Nat) => BadLam`; must reject",
            build=_ctor_type_lambda_reject,
            tags=("soundness", "inductive-validation"),
        )
    )

    # 19.12: Local let-binding value must not leak into shadowed lambda binder
    def _binder_local_reuse_value_reject() -> str:
        b = ExportBuilder()
        p = b.emit_eq_and_nat()
        x_n = b.name_str(0, "x")
        bv0 = b.bvar(0)
        fn_ty = b.forall_e(x_n, p.nat_c, p.nat_c)
        # lhs := let x : Nat := 0 in (fun (x : Nat) => x)   (equals `id`, NOT `const 0`!)
        lhs = b.let_e(x_n, p.nat_c, p.nat_zero_c, b.lam(x_n, p.nat_c, bv0))
        # rhs := fun (x : Nat) => 0
        rhs = b.lam(x_n, p.nat_c, p.nat_zero_c)
        b.add_eq_check_thm(p, "binder_local_reuse_bad", fn_ty, lhs, rhs)
        return b.finish()

    out.append(
        TestCase(
            id="binder_local_reuse_value_reject",
            category=cat,
            expected="reject",
            origin="Cross-mined live Arena bug (bugs/binder-local-reuse-value)",
            spec_rule="Inner lambda binder must shadow outer let-binding value rather than reusing it",
            description="Attempts to equate `let x := 0 in (fun x => x)` with `fun x => 0` via Eq.refl",
            build=_binder_local_reuse_value_reject,
            tags=("soundness", "binder-scope", "zeta"),
        )
    )

    # 19.13: Dropped universe level argument on polymorphic structure constant inside projection
    def _const_drop_level_proj_reject() -> str:
        b = ExportBuilder()
        p = b.emit_eq_and_nat()
        u_n = b.name_str(0, "u")
        v_n = b.name_str(0, "v")
        lu = b.level_param(u_n)
        lv = b.level_param(v_n)
        su = b.sort(b.level_succ(lu))
        sv = b.sort(lv)
        box_n = b.name_str(0, "Box")
        mk_n = b.name_str(box_n, "mk")
        rec_n = b.name_str(box_n, "rec")
        a_n, x_n, m_n, h_n, t_n = (
            b.name_str(0, "a"),
            b.name_str(0, "x"),
            b.name_str(0, "motive"),
            b.name_str(0, "mk"),
            b.name_str(0, "t"),
        )
        bv0, bv1, bv2, bv3 = (b.bvar(i) for i in range(4))
        box_u = b.cnst(box_n, [lu])
        mk_u = b.cnst(mk_n, [lu])
        box_ty = b.forall_e(a_n, su, su)
        mk_ty = b.forall_e(a_n, su, b.forall_e(x_n, bv0, b.app(box_u, bv1)))
        mot_ty = b.forall_e(t_n, b.app(box_u, bv0), sv)
        min_ty = b.forall_e(x_n, bv1, b.app(bv1, b.apps(mk_u, [bv2, bv0])))
        rec_ty = b.forall_e(
            a_n,
            su,
            b.forall_e(
                m_n,
                mot_ty,
                b.forall_e(
                    h_n,
                    min_ty,
                    b.forall_e(t_n, b.app(box_u, bv2), b.app(bv2, bv0)),
                ),
            ),
        )
        rhs = b.lam(
            a_n,
            su,
            b.lam(m_n, mot_ty, b.lam(h_n, min_ty, b.lam(x_n, bv2, b.app(bv1, bv0)))),
        )
        b.add_inductive(
            types=[
                {
                    "name": box_n,
                    "levelParams": [u_n],
                    "type": box_ty,
                    "numParams": 1,
                    "numIndices": 0,
                    "all": [box_n],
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
                    "induct": box_n,
                    "cidx": 0,
                    "numParams": 1,
                    "numFields": 1,
                }
            ],
            recs=[
                {
                    "name": rec_n,
                    "levelParams": [v_n, u_n],
                    "type": rec_ty,
                    "all": [box_n],
                    "numParams": 1,
                    "numIndices": 0,
                    "numMotives": 1,
                    "numMinors": 1,
                    "rules": [{"ctor": mk_n, "nfields": 1, "rhs": rhs}],
                    "k": False,
                }
            ],
        )
        # Drop the universe level argument on `Box.mk` (passing `[]` instead of `[l1]`) and project!
        bad_mk = b.apps(b.cnst(mk_n, []), [p.nat_c, p.nat_zero_c])
        bad_proj = b.proj(box_n, 0, bad_mk)
        b.add_def(b.name_str(0, "dropped_level_proj_bad"), [], p.nat_c, bad_proj, {"regular": 1})
        return b.finish()

    out.append(
        TestCase(
            id="const_drop_level_proj_reject",
            category=cat,
            expected="reject",
            origin="Cross-mined live Arena bug (const-drop-level)",
            spec_rule="Every constant occurrence must supply the exact declared number of universe level arguments",
            description="Projects from Box.mk with its universe level argument dropped; must reject",
            build=_const_drop_level_proj_reject,
            tags=("soundness", "universe-levels", "projections"),
        )
    )

    return out
