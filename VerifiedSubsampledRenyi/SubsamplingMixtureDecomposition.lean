import Mathlib.Data.Nat.Choose.Basic

namespace VerifiedSubsampledRenyi.SubsamplingMixtureDecomposition

/-- Pascal's identity in the without-replacement partition:
`C(n - 1, m) + C(n - 1, m - 1) = C(n, m)`. -/
lemma without_replacement_pascal
    (m n : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n) :
    Nat.choose (n - 1) m + Nat.choose (n - 1) (m - 1) = Nat.choose n m := by
  rcases n with _ | k
  · omega
  rcases m with _ | j
  · omega
  calc
    Nat.choose k (j + 1) + Nat.choose k j
        = Nat.choose k j + Nat.choose k (j + 1) := Nat.add_comm _ _
    _ = Nat.choose (k + 1) (j + 1) := (Nat.choose_succ_succ k j).symm

/-- The inclusion weight in binomial form:
`(k + 1) * C(k, j) = C(k + 1, j + 1) * (j + 1)`,
so `n * C(n - 1, m - 1) = C(n, m) * m`. -/
lemma without_replacement_gamma
    (m n : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n) :
    n * Nat.choose (n - 1) (m - 1) = Nat.choose n m * m := by
  rcases n with _ | k
  · omega
  rcases m with _ | j
  · omega
  exact Nat.add_one_mul_choose_eq k j

/-- Wang–Ballé–Kasiviswanathan (AISTATS 2019): the without-replacement
inclusion weight `C(n - 1, m - 1) / C(n, m)` equals `m / n`.
The binomial form is Pascal's recurrence together with
`(k + 1) * C(k, j) = C(k + 1, j + 1) * (j + 1)`. -/
theorem without_replacement_partition_and_gamma_identity
    (m n : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n) :
    Nat.choose (n - 1) m + Nat.choose (n - 1) (m - 1) = Nat.choose n m ∧
      n * Nat.choose (n - 1) (m - 1) = Nat.choose n m * m :=
  ⟨without_replacement_pascal m n hm hmn, without_replacement_gamma m n hm hmn⟩

end VerifiedSubsampledRenyi.SubsamplingMixtureDecomposition
