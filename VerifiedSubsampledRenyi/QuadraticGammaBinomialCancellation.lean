import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

namespace VerifiedSubsampledRenyi.QuadraticGammaBinomialCancellation

/-- Pointwise binomial expansion of the subsampled second moment:
`p (1 + γ (r - 1))² = p + 2 γ (p r - p) + γ² p (r - 1)²`. -/
lemma subsampled_second_moment_expand
    (p r : ℝ) (γ : ℝ) :
    p * (1 + γ * (r - 1)) ^ 2 =
      p + 2 * γ * (p * r - p) + γ ^ 2 * (p * (r - 1) ^ 2) := by
  ring

/-- The linear cross term vanishes because `p` and `q` are both probability
mass functions: `∑ (q y - p y) = ∑ q - ∑ p = 1 - 1 = 0`. -/
lemma linear_cross_term_vanishes
    {k : ℕ} (p q : Fin k → ℝ)
    (hp : Finset.univ.sum p = 1) (hq : Finset.univ.sum q = 1) :
    Finset.univ.sum (fun y => q y - p y) = 0 := by
  rw [Finset.sum_sub_distrib, hq, hp]
  ring

/-- Wang–Ballé–Kasiviswanathan (AISTATS 2019), α = 2:
the linear `O(γ)` term in the subsampled second moment vanishes identically
because both `p` and `q` are probability mass functions and `q y = p y * r y`,
leaving a pure quadratic `O(γ²)` amplification bound. -/
theorem alpha_two_subsampled_moment_cancels_linear_gamma_identically
    {k : ℕ} (p q r : Fin k → ℝ)
    (hp : Finset.univ.sum p = 1) (hq : Finset.univ.sum q = 1)
    (hr : ∀ y, q y = p y * r y) (γ : ℝ) :
    Finset.univ.sum (fun y => p y * (1 + γ * (r y - 1)) ^ 2) =
      1 + γ ^ 2 * Finset.univ.sum (fun y => p y * (r y - 1) ^ 2) := by
  have hpoint :
      ∀ y, p y * (1 + γ * (r y - 1)) ^ 2 =
        p y + 2 * γ * (q y - p y) + γ ^ 2 * (p y * (r y - 1) ^ 2) := by
    intro y
    rw [subsampled_second_moment_expand (p y) (r y) γ, ← hr y]
  rw [Finset.sum_congr rfl (fun y _ => hpoint y)]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  rw [← Finset.mul_sum, ← Finset.mul_sum, hp, linear_cross_term_vanishes p q hp hq]
  ring

end VerifiedSubsampledRenyi.QuadraticGammaBinomialCancellation
