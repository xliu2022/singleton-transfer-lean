module

public import SingletonTransfer.Palette.ConditionalDegreeBounds
public import SingletonTransfer.Weighted.MomentNumeric

/-!
# Maximum color weight above the product threshold

The rainbow conditional-degree bound and optimality give the first conclusion
of the manuscript's moment lemma, including colors of zero weight.
-/

@[expose] public section

namespace SingletonTransfer.Palette

open scoped BigOperators

universe v
variable {k : ℕ} {V : Type v} [Fintype V]

theorem optimal_weight_lt_div (P : Palette k V) (hP : P.Rainbow) (hk : 3 ≤ k)
    {q : ℝ} (hq : 2 * (k.choose 2 : ℝ) ≤ q)
    {μ : V → ℝ} (hμ : IsProbabilityWeight μ)
    (hopt : weightedValue P μ = lagrangian P)
    (hdensity : MomentBounds.threshold k q < lagrangian P) (x : V) :
    μ x < (k : ℝ) / q := by
  apply MomentBounds.max_weight_numeric hk hq (hμ.1 x) (hμ.le_one x) hdensity
  by_cases hx : 0 < μ x
  · exact lagrangian_le_one_sub_weight_pow P hP (by omega) hμ hopt hx
  · have hx0 : μ x = 0 := le_antisymm (le_of_not_gt hx) (hμ.1 x)
    simpa [hx0] using lagrangian_le_one P

/-- A uniform upper bound on probability weights bounds their second moment. -/
theorem sum_sq_le_of_weight_le {μ : V → ℝ} (hμ : IsProbabilityWeight μ)
    {B : ℝ} (hmax : ∀ x, μ x ≤ B) : (∑ x, μ x ^ 2) ≤ B := by
  calc
    (∑ x, μ x ^ 2) ≤ ∑ x, B * μ x := by
      apply Finset.sum_le_sum
      intro x _
      simpa only [pow_two] using mul_le_mul_of_nonneg_right (hmax x) (hμ.1 x)
    _ = B := by rw [← Finset.mul_sum, hμ.2, mul_one]

/-- The same upper bound compares the third and second moments. -/
theorem sum_cube_le_mul_sum_sq {μ : V → ℝ} {B : ℝ}
    (hmax : ∀ x, μ x ≤ B) : (∑ x, μ x ^ 3) ≤ B * ∑ x, μ x ^ 2 := by
  calc
    (∑ x, μ x ^ 3) ≤ ∑ x, B * μ x ^ 2 := by
      apply Finset.sum_le_sum
      intro x _
      calc
        μ x ^ 3 = μ x * μ x ^ 2 := by ring
        _ ≤ B * μ x ^ 2 := mul_le_mul_of_nonneg_right (hmax x) (sq_nonneg (μ x))
    _ = B * ∑ x, μ x ^ 2 := by rw [Finset.mul_sum]

/-- The power-sum inputs to the Bonferroni estimate at an optimal weighting. -/
theorem optimal_power_sums_le (P : Palette k V) (hP : P.Rainbow) (hk : 3 ≤ k)
    {q : ℝ} (hq : 2 * (k.choose 2 : ℝ) ≤ q)
    {μ : V → ℝ} (hμ : IsProbabilityWeight μ)
    (hopt : weightedValue P μ = lagrangian P)
    (hdensity : MomentBounds.threshold k q < lagrangian P) :
    (∑ x, μ x ^ 2) ≤ (k : ℝ) / q ∧
      (∑ x, μ x ^ 3) ≤ (k : ℝ) / q * ∑ x, μ x ^ 2 := by
  have hmax (x : V) := (optimal_weight_lt_div P hP hk hq hμ hopt hdensity x).le
  exact ⟨sum_sq_le_of_weight_le hμ hmax, sum_cube_le_mul_sum_sq hmax⟩

end SingletonTransfer.Palette
