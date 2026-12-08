import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace VerifiedSubsampledRenyi.AnalyticalMomentsAccountantComposition

/-- Cancelling a nonzero step count against a per-step factor `c / T`. -/
lemma step_count_cancels_div (T c : ℝ) (hT : T ≠ 0) :
    T * (c / T) = c := by
  field_simp [hT]

/-- The `T`-fold sum of a homogeneous per-step cost factors as `(T * c) * γ²`. -/
lemma homogeneous_sum_factors (T c γ : ℝ) :
    T * (c * γ ^ 2) = (T * c) * γ ^ 2 := by
  ring

/-- Wang–Ballé–Kasiviswanathan (AISTATS 2019), homogeneous composition:
if each step has subsampled RDP `c · γ²` and the sampling rate scales as
`γ = b / √T` (so `γ² = b² / T`), then `T` steps cost a `T`-independent budget
`T · (c · b² / T) = c · b²`. -/
theorem t_steps_at_rate_one_over_sqrt_t_yields_constant_rdp_budget
    (T c b : ℝ) (hT : T ≠ 0) :
    T * (c * (b ^ 2 / T)) = c * b ^ 2 := by
  field_simp [hT]

end VerifiedSubsampledRenyi.AnalyticalMomentsAccountantComposition
