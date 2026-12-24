# lean4-kernel-conformance

A zero-dependency, push-button **4-Gate Verification Harness, N-Way Differential Fuzzer, Auto-Shrinker, and Historical Bug-Regression Suite** for Lean 4 external kernel checkers (`lean4export 3.1.0` NDJSON).

> **Core Principle:** Replaying official Lean `tests/` or passing Mathlib only measures **completeness**—and diffing solely against official C++ Lean inherits correlated bugs. Measuring **soundness** requires adversarial bypass-the-elaborator export mutation, independent & formally verified N-way oracles (`con-leche`, `con-ron`, `nanoda`), metamorphic PL invariants, and tight-stack/resource torture tests.

## Quick Start (Single Push-Button Entry Point)

```bash
# Run the fast 4-Gate verification harness against any lean4export 3.1.0 checker:
./scripts/verify.sh \
  --bin /path/to/hyperlean \
  --name hyperlean \
  --tier fast \
  --alt-env HYPERLEAN_RETENTION=50000 \
  --stack-mb 4

# Run the longer nightly fuzzing tier (500+ type-theory-aware mutations + Arena slice):
./scripts/verify.sh \
  --bin /path/to/hyperlean \
  --name hyperlean \
  --tier nightly \
  --arena-dir /path/to/lean-kernel-arena/_build/tests

# Score multiple checkers side-by-side (auto-discovers con-leche, con-ron, nanoda):
python3 scripts/scorecard.py \
  --checker hyperlean=/path/to/hyperlean \
  --include-bundled-oracles
```

## The 4 Explicit Verification Gates

Every checker is evaluated under the **`lean-kernel-arena` 3-valued exit contract**:
- `0` = accept
- `1` = reject (type error / soundness violation)
- `2` = decline (unsupported feature or bounded resource limit)
- Any crash, panic, stack overflow (`SIGABRT` / `134`), segfault (`139`), OOM, or timeout is a **hard failure**.

| Gate | What It Enforces | Tooling |
| --- | --- | --- |
| **1. Soundness Gate** *(Highest Priority)* | Zero false accepts (`target=0` while verified/consensus oracles return `1`), zero crashes. Runs 12-category spec/historical-bug suite + permanent `regressions/` + type-theory-aware `.ndjson` mutation fuzzing against an N-way oracle (`con-leche --verified`, `con-ron --verified`, `nanoda_bin`, plus custom `--oracle`s). Automatically delta-shrinks any discrepancy or crash into `regressions/`. | `scripts/scorecard.py`, `scripts/nway_oracle.py`, `scripts/fuzz_differential.py`, `scripts/shrinker.py` |
| **2. Completeness & Metamorphic PL Invariants** | EMI-style meaning-preserving perturbations on valid exports (alpha-renaming, sparse ID renumbering, transparent `mdata` injection, dead `letE` wrapping), optimization-toggle equivalence (`--alt-env`), optional Arena slice (`--arena-dir`), and official `leanprover/lean4` native test adapter (explicitly tagged **Completeness only**). | `scripts/metamorphic.py`, `scripts/run_lean4_native.py` |
| **3. Systems Hygiene & Determinism** | Identical verdicts across `-j 1`, `-j 2`, `-j 4`; tight-stack (`--stack-mb 4`) torture & `Nat.shiftLeft 1 (2^30)` OOM bomb suite with Peak RSS logging (`wait4`); optional sanitizer/static-analysis hook (`--sanitizer-cmd`). | `scripts/hygiene.py` |
| **4. Structured Reporting & Assurance Tagging** | Prints a 4-signal pass/fail summary table tagged with Assurance Tier (`Empirical [Fuzz + N-Way]` vs `Refinement-Proved`) and exits non-zero on any regression. | `scripts/verify.sh` |

## 19-Category Spec & Historical Bug Matrix (136 Vectors)

All `vectors/<category>/*.ndjson` files are pre-generated and committed alongside `manifest.json` (regenerated deterministically via `python3 scripts/generate.py`), so you do **not** need Lean installed just to run the conformance suite!

| # | Category | Focus & Historical Bugs Covered |
| --- | --- | --- |
| `01` | `01-export-integrity` | Duplicate decls/params, anonymous decls, loose `bvar`s, forward refs, constant level arity, `unsafe` isolation, transparent `mdata` |
| `02` | `02-universe-levels` | `imax u 0 == 0`, `imax u (succ v) == max`, `max` algebra, `imax != max`, undeclared level params, Girard `Type : Type`, level-only closure aliasing (`closure-level-subst`) |
| `03` | `03-conversion-opacity` | Beta/zeta, theorem `Prop` check, `opaque` non-unfolding, `@[irreducible]` `def` MUST unfold, unused ill-typed `letE`, trimmed lambda telescopes |
| `04` | `04-eta-proof-irrelevance` | Function eta, `Prop` proof irrelevance vs `Type` distinctness, structure eta, unit-like eta, no-eta on indexed/recursive 1-ctor inductives |
| `05` | `05-projections` | `Type` & `Prop` projections, forbidden data projection from `Prop`, multi-ctor rejection, `kernelProjSname` wrong struct name, OOB index, recursive 1-ctor projection |
| `06` | `06-inductive-positivity` | Direct negative, double negative, WHNF-hidden negative (`def NegAlias`), valid reflexive strictly positive `InfTree` |
| `07` | `07-inductive-elim-k-rec` | Large elim (`False` allowed vs `Or`/`Exists` rejected), forged `k: true` flag, forged recursor rule RHS, open `Eq` K-reduction |
| `08` | `08-mutual-nested-inductive` | Mutual `Even`/`Odd` iota reduction, corrupted mutual recursor rejection, `letE` zeta inside constructor types |
| `09` | `09-quotients` | `Quot.lift` reduction, `Quot` rejected when `Eq` is missing |
| `10` | `10-primitives-bignat` | `Init.Prelude` structural validation (rejects forged empty `Nat` + `natVal`), 100-bit `BigNat` arithmetic & saturating sub, open-child `Nat.add (Nat.mul x 0) 1 == 1` |
| `11` | `11-open-term-cache-traps` | Open structure eta & open `Nat.add` inside `check_inductive`, universe-polymorphic specialization parametricity (`u=0` vs `u=1`) |
| `12` | `12-stack-safety-stress` | `2^19` left-nested & `2^17` right-nested `Nat.add` (PGO stack-overflow reproducers!), `2^17` `Nat.succ`, `20k` `Proj` chains, `20k` `Let` telescopes |
| `13` | `13-cache-state-isolation` | Cross-declaration overlay level-param leaks, swapped `[u, v]`/`[v, u]` cache isolation, `unsafe`->`safe` memo isolation, `opaque` vs `def` shared-body isolation |
| `14` | `14-binder-scope-infer-paths` | `infer`-only (`type_of(Pi)`) `FVar` aliasing via `proof_irrel`, distinct identical-domain dependent binders, escaping `let` locals, `nondep=true` zeta, `bvar >= 64` bitmask boundary, pervasive `MData` |
| `15` | `15-fastpath-opt-traps` | K-recursor false index equality (`Eq Bool true false`), unused-arg dependent domain partial apps, polymorphic `Prop` `Proj` at `u=1`, over-applied `Quot.lift`, `eta_struct` LHS/RHS symmetry |
| `16` | `16-sentinels-names-boundaries` | Macro-scoped names (`_@`/`_hyg`), `u64` numeric name components (`0` vs `2^32` vs `2^63-1`), `2^64-1`/`2^64` BigNat boundary & wraparound, anti-hash-consing duplicate `ie` IDs |
| `17` | `17-recursor-and-inductive-forgery` | Arena's #1 killers: `rec-rule`/`rec-type` proof-irrel forgery, `inductive-undeclared-universe`, `inductive-split-all`, `unit-rec-rule`, motive univ collision, indexed struct-eta, `eta_struct` param mismatch, non-uniform mutual blocks, ctor return/param forgery |
| `18` | `18-bad-prelude-and-literals` | Live Arena `bad-prelude` killers: empty/wrong-ctor `String` literals, swapped `Bool` + forged `Nat.beq`, `axiom`/`wrong-type` `Nat.add`, `strVal` without `String`, ill-typed `let` in decl `type`, `Nat.rec` on literals, `Nat` zero/`2^64` edges |
| `19` | `19-cross-mined-live-arena-bugs` | Cross-mined live Arena bugs: `unit-eta` scratch-cache isolation, sampling-bypassed `Nat.lor`/`Nat.land`, large `Nat.pow` & `0^(2^64)`/`1^(2^64)`, symbolic `Nat.add` `2^64`/`2^100` offsets, polynomial `max`-of-`imax` chains, bare-lambda ctor type, shadowed `let`->`lam` local reuse, dropped constant universe level on `Proj` |

See [`docs/BUG_CATALOG.md`](docs/BUG_CATALOG.md) for detailed root-cause writeups of every historical bug class, and [`docs/VERIFICATION_ARCHITECTURE.md`](docs/VERIFICATION_ARCHITECTURE.md) for the two-tier assurance ladder (`Empirical [Fuzz + N-Way]` -> `Refinement-Proved`, including architectural lessons from `zksecurity/leap`'s Charon/Aeneas/`metalean` proof chain).

## Regenerating Vectors & Adding New Regressions

```bash
# Regenerate all vectors/ and manifest.json deterministically
python3 scripts/generate.py

# Run N-way oracle directly on any single .ndjson file
python3 scripts/nway_oracle.py vectors/10-primitives-bignat/nat_lit_forged_nat_reject.ndjson
```

Any discrepancy or crash found by `scripts/fuzz_differential.py` is automatically delta-shrunk (declaration slicing + ddmin + unused `ie`/`il`/`in` GC) and persisted into `regressions/` so it runs automatically in Gate 1 on every future `./scripts/verify.sh` invocation.

## License

Apache-2.0. See [`LICENSE`](LICENSE).
