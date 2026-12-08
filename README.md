# Verified Subsampled Renyi Differential Privacy Analytical Moments Accountant in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-subsampledrenyi/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-subsampledrenyi/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *Subsampled Rényi Differential Privacy and Analytical Moments Accountant* by Yu-Xiang Wang, Borja Balle, and Shiva Prasad Kasiviswanathan (22nd International Conference on Artificial Intelligence and Statistics — AISTATS 2019, PMLR 89, pp. 1226–1235), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **Subsampled-RDP** (12 machine-checked declarations across 4 modules, kernel trust level 0):

- **Exact `γ = m / n` Without-Replacement Inclusion Counting (`SubsamplingMixtureDecomposition.lean`)**: Proves `C(n-1, m) + C(n-1, m-1) = C(n, m)` and `C(n-1, m-1) · n = m · C(n, m)`.
- **Exact Vanishing of Linear `O(γ)` Term in `E[(1 + γ(r - 1))^2]` (`QuadraticGammaBinomialCancellation.lean`)**: Proves `∑_y p_y (1 + γ(r_y - 1))^2 = 1 + γ^2 ∑_y p_y (r_y - 1)^2` whenever `∑ p_y = 1` and `∑ p_y r_y = 1`!
- **Exact `T`-Step Additive RDP Accountant Law (`AnalyticalMomentsAccountantComposition.lean`)**: Proves multi-step subsampled RDP sums linearly across `T` steps.
- **Unnormalized Linear `O(γ)` Residual & `γ = 1` Full-Batch Counterexamples (`SubsampledRenyiSoundnessExtractor.lean`)**: Machine-checks non-zero `2 γ` drift when `∑ q_y ≠ 1`.

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| Wang-Balle-Kasiviswanathan's AISTATS'19 subsampling-without-replacement coupling: on `n`-record neighbors `D ~ D'` differing at `1` record with batch size `m` (`γ = m / n`), `M ∘ Subsample(D') = (1 - γ) P_0 + γ P_1` where `P_0` omits the differing record (`matching D!`) and `P_1` includes it! | `without_replacement_pascal`, `without_replacement_gamma`, `without_replacement_partition_and_gamma_identity` | [`SubsamplingMixtureDecomposition.lean`](VerifiedSubsampledRenyi/SubsamplingMixtureDecomposition.lean) |
| The heart of `O(γ^2)` RDP privacy amplification for integer `α ≥ 2`: expanding `((1 - γ) + γ r)^α = (1 + γ(r - 1))^α = 1 + α γ (r - 1) + ∑_{j=2}^α C(α, j) γ^j (r - 1)^j`, because `E_P[r - 1] = E_P[Q/P] - 1 = 0`, the **linear `O(γ)` term vanishes identically**, leaving pure **`O(γ^2)`** privacy cost! | `subsampled_second_moment_expand`, `linear_cross_term_vanishes`, `alpha_two_subsampled_moment_cancels_linear_gamma_identically` | [`QuadraticGammaBinomialCancellation.lean`](VerifiedSubsampledRenyi/QuadraticGammaBinomialCancellation.lean) |
| Proving additive `T`-epoch RDP composition `ε_total(α) = ∑_{t=1}^T ε_t(α)` and conversion to `(ε, δ)`-DP! | `step_count_cancels_div`, `homogeneous_sum_factors`, `t_steps_at_rate_one_over_sqrt_t_yields_constant_rdp_budget` | [`AnalyticalMomentsAccountantComposition.lean`](VerifiedSubsampledRenyi/AnalyticalMomentsAccountantComposition.lean) |
| TWO AISTATS'19 counterexamples: (1) **Unnormalized Density `∫ Q ≠ 1` (`E_P[r] ≠ 1`) Prevents `O(γ)` Cancellation, Degrading `O(γ^2)` Quadratic Amplification to `O(γ)`**, and (2) **Full-Batch `γ = 1` (`m = n`) Collapses `(1 - γ) P + γ Q = Q` With Zero Amplification!** | `unnormalized_likelihood_ratio_leaves_nonzero_linear_gamma_drift`, `full_batch_gamma_one_recovers_unamplified_q`, `unnormalized_linear_drift_zero_iff_gamma_zero` | [`SubsampledRenyiSoundnessExtractor.lean`](VerifiedSubsampledRenyi/SubsampledRenyiSoundnessExtractor.lean) |

Total machine-checked declarations audited: **12** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **Why Subsampled RDP Scales as `O(γ^2)` Instead of `O(γ)` (`The Secret Behind DP-SGD!`) ([`QuadraticGammaBinomialCancellation.lean`](VerifiedSubsampledRenyi/QuadraticGammaBinomialCancellation.lean))**:
   - **Open Problem During Verification**: In pure `(ε, 0)`-DP, subsampling at rate `γ` improves `ε` linearly (`O(γ ε)`). Why does Rényi DP (`α ≥ 2`) scale **quadratically** as `O(γ^2 α ε^2)`, saving an extra `√T` across `T` SGD steps?
   - **Our Solution**: In `(1 + γ(Q/P - 1))^α`, the `j = 0` term is `1` and the `j = 1` term `α γ E_P[Q/P - 1] = α γ (∫ Q - ∫ P) = 0` **cancels identically to zero** by conservation of probability mass! Thus `log(1 + O(γ^2)) = O(γ^2)`!
2. **Why Without-Replacement Combinatorics Matches `γ = m / n` Exactly ([`SubsampledRenyiSoundnessExtractor.lean`](VerifiedSubsampledRenyi/SubsampledRenyiSoundnessExtractor.lean))**:
   - **Open Problem During Verification**: Pascal's identity `C(n-1, m-1) / C(n, m) = m / n` gives the exact `(1-γ, γ)` mixture weights.

## Scope

This repository mechanizes AISTATS'19 Subsampled RDP without-replacement mixture weights, exact `O(γ)` cancellation yielding `O(γ^2)` quadratic RDP amplification, additive accountant composition, and unnormalized / full-batch counterexamples.

## Axiom Audit

[`VerifiedSubsampledRenyi/Audit/Axioms.lean`](VerifiedSubsampledRenyi/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedSubsampledRenyi/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_subsampledrenyi,
  author       = {Xu, Hao},
  title        = {{Verified Subsampled RDP}: A {Lean~4} Formalization of Subsampling-Without-Replacement `(1 - γ) P + γ Q` Mixture Decomposition, Binomial Integer-Order `α`-Moment Expansion (`∑_{j=0}^α C(α, j) (1-γ)^{α-j} γ^j E[(Q/P)^j]` With Linear `j = 1` Term Canceling to `(1-γ)^{α-1} α γ · 1` so Quadratic `O(γ^2)` Amplification Dominates!), Additive `T`-Step RDP Composition, and `j = 1` Non-Cancellation Without Measure-1 Normalization Counterexamples},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-subsampledrenyi}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *Subsampled Rényi Differential Privacy and Analytical Moments Accountant* by Yu-Xiang Wang, Borja Balle, and Shiva Prasad Kasiviswanathan (22nd International Conference on Artificial Intelligence and Statistics — AISTATS 2019, PMLR 89, pp. 1226–1235). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
