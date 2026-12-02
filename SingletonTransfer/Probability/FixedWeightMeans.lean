module

public import SingletonTransfer.Weighted.FixedSampling
public import SingletonTransfer.Weighted.BoxMean

/-!
# Mixing fixed-coordinate experiments and bounding expected deficits

The full independent law is the actual mixture of its fixed-coordinate
laws. A lower-tail bound for a nonnegative count gives an upper bound on
its expected positive shortfall, using only finite weighted sums.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.WeightedKernel

open scoped BigOperators

universe u v
variable {I : Type u} {C : Type v} [Fintype I] [DecidableEq I] [Fintype C]

omit [DecidableEq I] in
theorem sum_weight_mul_fixedWeight (w : C → ℝ) (i : I) (χ : I → C) :
    (∑ c, w c * fixedWeight w i c χ) = ∏ j, w (χ j) := by
  classical
  simp only [fixedWeight, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ↓reduceIte]
  let instIDec : DecidableEq I := Classical.decEq _
  exact Finset.mul_prod_erase Finset.univ (fun j => w (χ j)) (Finset.mem_univ i)

/-- Conditioning on every possible color and then mixing recovers the
original finite independent expectation exactly. -/
theorem mean_fixedWeight_mixture (w : C → ℝ) (i : I) (f : (I → C) → ℝ) :
    (∑ c, w c * mean (fixedWeight w i c) f) =
      mean (piWeight (fun _ : I => w)) f := by
  simp only [mean, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, sum_weight_mul_fixedWeight]
  rfl

/-- An expected deficit is at most the mean margin plus the tail error
times a bound on the largest possible deficit. -/
theorem mean_positive_shortfall_le_of_lower_tail {X : Type u} [Fintype X]
    {μ : X → ℝ} (hμ : Palette.IsProbabilityWeight μ) (f : X → ℝ)
    (hf : ∀ x, 0 ≤ f x) {b L t B p : ℝ}
    (hmargin : 0 ≤ L + t) (hB : 0 ≤ B) (hb : b ≤ B)
    (hmean : b ≤ mean μ f + L)
    (htail : (∑ x, if f x - mean μ f ≤ -t then μ x else 0) ≤ p) :
    mean μ (fun x => max 0 (b - f x)) ≤ L + t + B * p := by
  classical
  have hpoint (x : X) : max 0 (b - f x) ≤
      L + t + B * (if f x - mean μ f ≤ -t then 1 else 0) := by
    by_cases hx : f x - mean μ f ≤ -t
    · simp only [hx, ↓reduceIte, mul_one]
      exact (max_le hB (by linarith only [hb, hf x])).trans (by linarith only [hmargin])
    · simp only [hx, ↓reduceIte, mul_zero, add_zero]
      apply max_le hmargin
      linarith only [hmean, lt_of_not_ge hx]
  have h := mean_mono hμ.1 hpoint
  have he : mean μ (fun x => L + t + B *
      (if f x - mean μ f ≤ -t then 1 else 0)) =
        L + t + B * (∑ x, if f x - mean μ f ≤ -t then μ x else 0) := by
    simp only [mean, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hμ.2, one_mul]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : f x - ∑ y, μ y * f y ≤ -t
    · simp only [hx, ↓reduceIte, mul_one]
      ring
    · simp only [hx, ↓reduceIte, mul_zero]
  rw [he] at h
  have htail' := mul_le_mul_of_nonneg_left htail hB
  linarith only [h, htail']

end SingletonTransfer.WeightedKernel
