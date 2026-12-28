# blackwell-dilemma-lean4

Lean 4 (`v4.34.1`) pure-Mathlib formalization of all mathematical results in §§2–4 and Appendix P1–P4 of *When More Payoff Information Hurts: Objective Alignment under Endogenous Actions* (`Li_Information_and_Feasible_Choices_2026`, Concept DOI `10.5281/zenodo.19251486`).

- **Toolchain**: `leanprover/lean4:v4.34.1`
- **Dependencies**: `mathlib` (`d13f23b723b8a846827a245b89c10fc7d3f11612`) only.
- **Verify root**: `Blackwell.VerifyRoot`
- **Audited endpoints**: `Blackwell/AxiomAudit.lean` (26 endpoints including `forward_flip`, `reverse_ceiling`, `strict_report_comparison`, `reversal`, `refinement_safe_iff_convex`, `two_action_boundary`, `W_mixed`, `mills_ratio`, `unique_minimizing_precision_strict`, `unique_minimizing_beta_strict`, and `bw_main`).
- **Permitted axioms**: strictly `[propext, Classical.choice, Quot.sound]`.
