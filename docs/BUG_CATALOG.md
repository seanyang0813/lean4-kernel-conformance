# Historical Lean 4 & External Kernel Bug Catalog

A living, community-reusable post-mortem catalog of real soundness, completeness, and crash bugs encountered across `leanprover/lean4`, `lean-kernel-arena`, and independent Lean 4 kernel implementations. Every bug class below has a minimal, standalone `lean4export 3.1.0` NDJSON reproducer in `vectors/` and a targeted mutator in `scripts/fuzz_differential.py`.

---

## 1. Export DAG & Declaration Integrity (`01-export-integrity`)

| Bug Class | Real-World Origin | Failure Mode | Vector |
| --- | --- | --- | --- |
| Loose `bvar` in top-level decl | Arena (`loose-bvar-value`) | Kernel evaluates out-of-bounds de Bruijn index or panics instead of rejecting | `loose_bvar_def_reject`, `loose_bvar_type_reject` |
| Forward declaration reference | Parallel checkers (Phase-2 visibility) | Multi-threaded verifier lets earlier declaration see later declaration | `forward_ref_const_reject` |
| Constant universe arity mismatch | Arena (`const-level-arity`) | Missing check `decl.levelParams.len() == const.us.len()` causes wrong level substitution | `const_level_arity_mismatch_reject` |
| Safe decl referencing `unsafe` axiom | Lean 4 anti-cheat | Safe theorem inherits unsoundness from `unsafe` constant | `unsafe_ref_from_safe_reject` |

## 2. Universe Level Algebra & Closures (`02-universe-levels`)

| Bug Class | Real-World Origin | Failure Mode | Vector |
| --- | --- | --- | --- |
| `imax u v` treated as `max u v` | Arena (`level-imax-normalization`) | Collapses `imax u v` when `v` could be `0` (`Prop`) | `imax_nonzero_mismatch_reject` |
| Undeclared universe parameter | Arena (`constlevels`) | Allows unbound `Param` level inside `Const` or `Sort` | `undeclared_level_param_const_reject`, `undeclared_level_param_sort_reject` |
| Level-only closure aliasing | Arena (`closure-level-subst`) | NbE/closure cache keys `(expr_id, env_id)` without `level_sub_id`, falsely equating `f.{0}` and `f.{1}` | `closure_level_subst_distinct_reject` |

## 3. Opacity, Let-Checking & Reduction (`03-conversion-opacity`)

| Bug Class | Real-World Origin | Failure Mode | Vector |
| --- | --- | --- | --- |
| Treating `@[irreducible]` as kernel-opaque | Common external checker mistake | Completeness failure: `hints: "opaque"` on `def` is an elaborator hint; kernel MUST still unfold it | `irreducible_def_must_unfold_ok` |
| Unfolding `opaque` or `thm` | Lean 4 spec | Soundness/spec violation: `opaque` and `thm` bodies are never delta-unfolded | `opaque_no_unfold_reject` |
| Skipping typecheck on unused `let` value | Dead-code optimizer trap | Accepts `let x : Nat := Prop in 0` when `x` is not referenced in body | `let_ill_typed_unused_reject` |

## 4. Eta & Proof Irrelevance (`04-eta-proof-irrelevance`)

| Bug Class | Real-World Origin | Failure Mode | Vector |
| --- | --- | --- | --- |
| Structure eta on indexed 0-field inductive | Common checker bug | Falsely equates inhabitants of indexed 0-field inductives | `indexed_zero_field_no_eta_reject` |
| Structure eta on recursive 1-ctor inductive | Common checker bug | Confuses "allows `.0` projection" with "allows structure eta" | `recursive_one_ctor_no_eta_reject` |

## 5. Projections (`05-projections`)

| Bug Class | Real-World Origin | Failure Mode | Vector |
| --- | --- | --- | --- |
| Data projection from `Prop` struct | Lean 4 spec (soundness critical) | Breaks proof irrelevance by extracting `Nat` from a `Prop` wrapper (`Exists`-like) | `proj_prop_struct_data_field_reject` |
| Wrong struct name (`kernelProjSname`) | `leanprover/lean4` | Ignores `proj.typeName` and projects field from an unrelated structure of same shape | `proj_wrong_sname_reject` |
| Projection on multi-ctor inductive | Arena (`proj-non-structure`) | Allows `.0` on `Bool` or multi-constructor types | `proj_non_structure_multi_ctor_reject` |

## 6. Inductives, Positivity, Large Elim & K-Reduction (`06–08`)

| Bug Class | Real-World Origin | Failure Mode | Vector |
| --- | --- | --- | --- |
| Direct / double / WHNF-hidden negative occurrence | Lean 4 spec (soundness critical) | Derives `False` via Russell/Hurkens-style self-application | `positivity_*_reject` |
| Illegal large elimination (`Or`, `Exists`) | Arena (`large-elim-prop-bool`) | Eliminates multi-ctor or data-carrying `Prop` into `Type` | `large_elim_or_prop_reject`, `large_elim_exists_prop_reject` |
| Forged `k: true` recursor flag | Arena (`nat-rec-k-lie`) | Trusts exported `k` boolean instead of deriving eligibility (`Prop`, 1 ctor, 0 fields) | `k_flag_forged_on_non_k_prop_reject` |
| Forged recursor rule RHS | Arena (`nat-rec-rules`) | Trusts exported iota rules instead of deriving recursor & rules from scratch | `forged_rec_rule_rhs_reject`, `mutual_even_odd_corrupted_rec_reject` |

## 7. Primitives & Forged Preludes (`09–10`)

| Bug Class | Real-World Origin | Failure Mode | Vector |
| --- | --- | --- | --- |
| `Quot` declared before `Eq` | Lean 4 spec | Accepts `Quot` axioms without structurally validated `Eq` | `quot_without_eq_reject` |
| Forged `Nat` inductive + `natVal` literal | Anti-cheat / forged prelude | Allows uninhabited 0-ctor `Nat` to be inhabited by `natVal "0"` (**caught in `nanoda` during N-way validation!**) | `nat_lit_forged_nat_reject`, `nat_lit_without_prelude_reject` |
| Open-child native `Nat` op abort | `hyperlean` iterative audit | Native `Nat` fast path aborts on `Nat.add (Nat.mul x 0) 1` instead of unfolding child `Nat.mul x 0 -> 0` | `nat_open_mul_zero_child_ok` |

## 8. Open-Term, Cache & Optimizer Traps (`11-open-term-cache-traps`)

| Bug Class | Real-World Origin | Failure Mode | Vector |
| --- | --- | --- | --- |
| Suppressed open-term reduction in `check_inductive` | `hyperlean` PR #495 audit | Reusing `deriving = true` suppresses open structure eta or open `Nat.add n 0` during inductive validation | `open_struct_eta_in_inductive_ok`, `open_nat_add_in_inductive_ok` |
| Universe-polymorphic compiled-rule aliasing | NbE specialization audit | Caching specialized struct split without level parametricity breaks across `u=0` vs `u=1` | `poly_derive_parametricity_ok`, `poly_derive_mismatch_reject` |

## 9. Deep Recursion & PGO Stack-Frame Bloat (`12-stack-safety-stress`)

| Bug Class | Real-World Origin | Failure Mode | Vector |
| --- | --- | --- | --- |
| PGO-only OS stack overflow on `2^19` `Nat.add` | Arena (`proj-applied-struct-bad`, `unfold-before-literal-*`) | Non-PGO build survives `524,288`-deep left-nested `Nat.add`, but PGO inlining bloats stack frames >512B and triggers `SIGABRT` (`rc=134`)! | `deep_nat_add_left_2p19_ok`, `deep_nat_add_left_2p19_reject` |
| Deep right-nested `Nat.add` / `Nat.succ` / `Proj` / `Let` | Generalization of PGO crash | Unbounded C-stack recursion in `reduce_nat_binop`, `proj_core`, `eval`, or `infer` | `deep_nat_add_right_2p17_*`, `deep_nat_succ_2p17_ok`, `deep_proj_chain_20k_*`, `deep_let_telescope_20k_*` |
| Huge shift DoS (`Nat.shiftLeft 1 (2^30)`) | Arena (`nat-shift-huge`) | Unbounded BigNat allocation triggers OOM kill instead of clean `Decline` (`rc=2`) | `hygiene.py` synthesized torture bomb |
