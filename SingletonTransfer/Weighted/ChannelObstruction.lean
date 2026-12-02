module

public import SingletonTransfer.Weighted.ChannelDeviation

/-! # A positive event of suppressed section masses forces a variance deficit -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.WeightedChannel

open scoped BigOperators
open WeightedKernel

universe u v

theorem MeanZeroBound.event_suppression {X : Type u} {Y : Type v} [Fintype X] [Fintype Y]
    {μ : X → ℝ} {ν : Y → ℝ} {K : Y → X → ℝ} {ε r : ℝ}
    (h : MeanZeroBound μ ν K ε) (hμ : Palette.IsProbabilityWeight μ)
    (hν : ∀ y, 0 ≤ ν y) (hK : Stationary μ ν K)
    (f : X → ℝ) (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    (E : Finset Y) (hE : 0 < mass ν E) (hr : r < mean μ f)
    (hsupp : ∀ y ∈ E, apply μ K f y ≤ r) :
    (mean μ f - r) ^ 2 * mass ν E ≤ ε ^ 2 * mean μ f := by
  classical
  let I := inner ν (indicator E) (fun y => apply μ K f y - mean μ f)
  have hinner : I = ∑ y ∈ E, ν y * (apply μ K f y - mean μ f) := by
    change (∑ y, ν y * indicator E y * (apply μ K f y - mean μ f)) = _
    calc
      _ = ∑ y, if y ∈ E then ν y * (apply μ K f y - mean μ f) else 0 := by
        apply Finset.sum_congr rfl
        intro y _
        by_cases hy : y ∈ E <;> simp [indicator, hy]
      _ = _ := by simp [Finset.sum_ite_mem]
  have hupper : I ≤ (r - mean μ f) * mass ν E := by
    rw [hinner, mass, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro y hy
    have hh := mul_le_mul_of_nonneg_left (sub_le_sub_right (hsupp y hy) (mean μ f)) (hν y)
    simpa only [mul_comm] using hh
  have hpos : 0 ≤ (mean μ f - r) * mass ν E := mul_nonneg (sub_nonneg.mpr hr.le) hE.le
  have hsq : ((mean μ f - r) * mass ν E) ^ 2 ≤ I ^ 2 := by
    have hh : (mean μ f - r) * mass ν E ≤ -I := by linarith
    simpa only [neg_sq] using pow_le_pow_left₀ hpos hh 2
  have hcov := h.event_deviation_sq_le hμ hν hK f hf0 hf1 E
  change I ^ 2 ≤ mass ν E * (ε ^ 2 * mean μ f) at hcov
  have hh : ((mean μ f - r) ^ 2 * mass ν E) * mass ν E ≤
      (ε ^ 2 * mean μ f) * mass ν E := by nlinarith only [hsq, hcov]
  exact (mul_le_mul_iff_of_pos_right hE).mp hh

end SingletonTransfer.WeightedChannel
