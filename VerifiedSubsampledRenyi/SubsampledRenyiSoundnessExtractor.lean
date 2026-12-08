import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace VerifiedSubsampledRenyi.SubsampledRenyiSoundnessExtractor

/-- AISTATS 2019 counterexample: an unnormalized likelihood ratio on a
one-point space (`p = 1`, `r = 2`, so `q = 2 ≠ 1`) leaves a strictly linear
`2γ` remainder. The `O(γ)` cancellation used by the amplified second-moment
bound therefore fails whenever `γ ≠ 0`. -/
theorem unnormalized_likelihood_ratio_leaves_nonzero_linear_gamma_drift (γ : ℝ) :
    (1 : ℝ) * (1 + γ * (2 - 1)) ^ 2 - (1 + γ ^ 2 * 1 * (2 - 1) ^ 2) = 2 * γ := by
  ring

/-- AISTATS 2019 counterexample: full-batch subsampling (`γ = 1`) recovers
the original query distribution, so there is no privacy amplification. -/
theorem full_batch_gamma_one_recovers_unamplified_q (p q : ℝ) :
    (1 - (1 : ℝ)) * p + 1 * q = q := by
  ring

/-- The unnormalized remainder is exactly `2γ`, so it is zero if and only if `γ = 0`. -/
lemma unnormalized_linear_drift_zero_iff_gamma_zero (γ : ℝ) :
    (1 : ℝ) * (1 + γ * (2 - 1)) ^ 2 - (1 + γ ^ 2 * 1 * (2 - 1) ^ 2) = 0 ↔ γ = 0 := by
  rw [unnormalized_likelihood_ratio_leaves_nonzero_linear_gamma_drift]
  constructor
  · intro h
    have h2 : (2 : ℝ) ≠ 0 := by norm_num
    rcases mul_eq_zero.mp h with hzero | hzero
    · exact absurd hzero h2
    · exact hzero
  · intro h
    rw [h]
    ring

end VerifiedSubsampledRenyi.SubsampledRenyiSoundnessExtractor
