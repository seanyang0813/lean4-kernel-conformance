"""Unified registry of all 19 Lean 4 Kernel Conformance & Adversarial Audit categories."""

from __future__ import annotations

from typing import List

from .suites_advanced import (
    cat_07_inductive_elim_k_rec,
    cat_08_mutual_nested_inductive,
    cat_09_quotients,
    cat_10_primitives_bignat,
    cat_11_open_term_cache_traps,
    cat_12_stack_safety_stress,
)
from .suites_adversarial import (
    cat_13_cache_state_isolation,
    cat_14_binder_scope_infer_paths,
    cat_15_fastpath_opt_traps,
    cat_16_sentinels_names_boundaries,
)
from .suites_arena_killers import (
    cat_17_recursor_and_inductive_forgery,
    cat_18_bad_prelude_and_literals,
)
from .suites_core import (
    TestCase,
    cat_01_export_integrity,
    cat_02_universe_levels,
    cat_03_conversion_opacity,
    cat_04_eta_proof_irrelevance,
    cat_05_projections,
    cat_06_inductive_positivity,
)
from .suites_cross_mined import cat_19_cross_mined_live_arena_bugs


def all_test_cases() -> List[TestCase]:
    cases: List[TestCase] = []
    for fn in (
        cat_01_export_integrity,
        cat_02_universe_levels,
        cat_03_conversion_opacity,
        cat_04_eta_proof_irrelevance,
        cat_05_projections,
        cat_06_inductive_positivity,
        cat_07_inductive_elim_k_rec,
        cat_08_mutual_nested_inductive,
        cat_09_quotients,
        cat_10_primitives_bignat,
        cat_11_open_term_cache_traps,
        cat_12_stack_safety_stress,
        cat_13_cache_state_isolation,
        cat_14_binder_scope_infer_paths,
        cat_15_fastpath_opt_traps,
        cat_16_sentinels_names_boundaries,
        cat_17_recursor_and_inductive_forgery,
        cat_18_bad_prelude_and_literals,
        cat_19_cross_mined_live_arena_bugs,
    ):
        cases.extend(fn())
    seen: set[str] = set()
    for c in cases:
        if c.id in seen:
            raise ValueError(f"Duplicate test case id: {c.id}")
        seen.add(c.id)
    return cases
