module

public import SingletonTransfer.Weighted.LawDistance

/-! # Bounding the actual finite law distance by tests in the unit interval -/

@[expose] public section

namespace SingletonTransfer.WeightedKernel

open scoped BigOperators

universe u

variable {X : Type u} [Fintype X]

theorem lawDistance_le_two_mul_of_unit_tests {μ ν : X → ℝ}
    (hμ : Palette.IsProbabilityWeight μ) (hν : Palette.IsProbabilityWeight ν)
    {δ : ℝ}
    (htest : ∀ f : X → ℝ, (∀ x, 0 ≤ f x) → (∀ x, f x ≤ 1) →
      |mean μ f - mean ν f| ≤ δ) : lawDistance μ ν ≤ 2 * δ := by
  classical
  let f : X → ℝ := fun x => if ν x ≤ μ x then 1 else 0
  have hf0 (x : X) : 0 ≤ f x := by dsimp [f]; split_ifs <;> norm_num
  have hf1 (x : X) : f x ≤ 1 := by dsimp [f]; split_ifs <;> norm_num
  have heq (x : X) : min (μ x) (ν x) = μ x - (μ x - ν x) * f x := by
    by_cases hx : ν x ≤ μ x
    · simp only [f, hx, ite_true, mul_one, min_eq_right hx]
      ring
    · simp only [f, hx, ite_false, mul_zero, sub_zero, min_eq_left (le_of_not_ge hx)]
  have hmin : (∑ x, min (μ x) (ν x)) = 1 - (mean μ f - mean ν f) := by
    simp only [heq, Finset.sum_sub_distrib, sub_mul, hμ.2, mean]
  rw [lawDistance_probability_eq hμ hν, hmin]
  have h := (le_abs_self (mean μ f - mean ν f)).trans (htest f hf0 hf1)
  linarith

end SingletonTransfer.WeightedKernel
