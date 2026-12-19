# Verification Architecture: From Empirical 4-Gate Assurance to Formal Refinement Proofs

This document lays out the two-tier assurance ladder for independent Lean 4 kernel checkers—combining our push-button **4-Gate Empirical Harness** (`Empirical [Fuzz + N-Way]`) with the **Formal Refinement-Proof Architecture** pioneered by [`zksecurity/leap`](https://github.com/zksecurity/leap) (`Refinement-Proved`) and [`con-leche`](https://github.com/leanprover/lean-kernel-arena/blob/master/checkers/con-leche.yaml) / [`Lean4Lean`](https://github.com/digama0/lean4lean).

---

## Why Testing Against Official Lean Alone Is Insufficient

1. **Completeness ≠ Soundness:** Replaying `leanprover/lean4/tests/` or checking Mathlib only verifies that valid proofs are accepted (*completeness*). A checker that ignores strict positivity, trusts exported recursor rules, or blindly returns `0` passes 100% of Mathlib!
2. **Correlated Bugs:** Diffing solely against the official C++ Lean kernel inherits any bugs shared by the official implementation. Soundness testing requires **independent and formally verified N-way oracles** (`con-leche --verified`, `con-ron --verified`, `nanoda_bin`, `leap-kernel`) plus bypass-the-elaborator `.ndjson` mutation fuzzing.
3. **Algorithmic Underapproximation:** Lean's algorithmic `isDefEq` intentionally underapproximates declarative type theory (and does not satisfy arbitrary textbook subject reduction or transitivity). Harnesses must test **soundness** (zero false accepts), **3-valued Arena compliance** (`0` accept, `1` reject, `2` decline, zero crashes/hangs), and **meaning-preserving metamorphic invariants**, not brittle heuristic equality.

---

## Tier A — `Empirical [Fuzz + N-Way]` (Implemented Here in `./scripts/verify.sh`)

| Gate | Purpose | Mechanism |
| --- | --- | --- |
| **Gate 1: Soundness** | Catch false accepts & crashes | 74 targeted spec/bug vectors (`vectors/01..12`) + permanent auto-shrunk `regressions/` + type-theory-aware `.ndjson` mutation fuzzer (`scripts/fuzz_differential.py`) checked against independent/verified N-way oracles (`scripts/nway_oracle.py`) + automatic declaration-slicing delta-shrinker (`scripts/shrinker.py`). |
| **Gate 2: Completeness & Metamorphic** | Catch completeness bugs & cache/shortcut aliasing | EMI perturbations (`alpha_rename`, `sparse_id_renumber`, `mdata_wrap`, `dead_let_wrap`), optimization-toggle equivalence (`--alt-env`), Arena slice (`--arena-dir`), and official Lean 4 native test adapter (`scripts/run_lean4_native.py`, explicitly labeled Completeness-only). |
| **Gate 3: Systems Hygiene & Determinism** | Catch races, PGO frame bloat, OOM bombs | Multi-thread determinism (`-j 1` vs `-j 2` vs `-j 4`), tight-stack (`--stack-mb 4`) stress & `Nat.pow 2 (2^30)` OOM torture suite with Peak RSS (`wait4`), plus sanitizer/clippy hook (`--sanitizer-cmd`). |
| **Gate 4: Reporting & Assurance Tagging** | Prevent silent regressions | Emits a 4-signal scorecard tagged with Assurance Tier and exits non-zero on any failure. |

---

## Tier B — `Refinement-Proved` (Lessons from `zksecurity/leap` & `con-leche`)

When moving a high-performance Rust Lean 4 kernel (such as `hyperlean`) from `Empirical [Fuzz + N-Way]` to machine-checked formal soundness, **`zksecurity/leap`** demonstrates how to achieve a **zero-`sorry` soundness & consistency proof with zero runtime speed trade-off**:

```text
Safe Rust production engine (NbE + caches + parallel pools + BLAKE3 snapshots)
   │  Charon + Aeneas extraction
   ▼
Extracted Lean 4 functional model
   │  Refinement proofs via intermediate Lean Value Kernel (Checker/Value)
   ▼
metalean typing rules (extended with nested inductives & generalized structure eta)
   │  Set-theoretic model (HasSetModel, assuming inaccessible cardinals)
   ▼
Soundness (`kernel_sound`), Non-Vacuity (`AdmitsAcceptingAndRejectingRuns`),
Whole-Env Consistency (`kernel_consistent`), & Multi-Process BLAKE3 Snapshot Soundness
```

### Key Architectural Practices Worth Adopting Widely

1. **Verify the Optimized Engine Directly:** Do not verify a slow reference checker and ship an unverified fast checker. Write the production engine in clean, Aeneas-friendly safe Rust (isolating any `unsafe` / FFI / NDJSON parsing outside the core) so the refinement proof applies directly to the optimized NbE + caching + checked-equation `Nat` arithmetic engine.
2. **Bridge with an Intermediate Value Kernel:** Introduce an unoptimized Lean value-based specification kernel mirroring the Rust evaluation strategy (values, closures, result reuse) without memory layout—decoupling metatheory proofs from Rust data-structure invariants.
3. **Prove Non-Vacuity Explicitly:** Pair soundness with `AdmitsAcceptingAndRejectingRuns` so the theorem cannot be satisfied vacuously by a checker that always rejects or diverges.
4. **Prove Multi-Process Snapshot / Incremental Soundness Under Collision Resistance:** Just as `Leap.Statement.MultiProcess.kernel_consistent` lifts soundness across processes sharing committed sections/snapshots up to a BLAKE3 collision, persistent incremental layers (`CheckAppend`, `ReloadDiff`, `ForkSnapshot`) can formally tie cache hits to content-addressed BLAKE3 hash provenance!
5. **Maintain Explicit `ASSUMPTIONS.md` & `deviations.tsv`:** Document the exact TCB boundary (compiler, Aeneas models, NDJSON parser, release-binary matching) and explicitly track every intentional or known deviation from official Lean alongside a dependency-slicing regression workflow (`slice.py`, `arena_depth.py`, `threads.py`).
