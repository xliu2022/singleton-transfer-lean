module

public import SingletonTransfer.Weighted.ChannelCorrelation

/-! # Cross-independent bounded functions for rectangular finite channels -/

@[expose] public section

namespace SingletonTransfer.WeightedChannel

open WeightedKernel

universe u v

variable {X : Type u} {Y : Type v} [Fintype X] [Fintype Y]

theorem MeanZeroBound.cross_mean_le_sq {μ : X → ℝ} {ν : Y → ℝ}
    {K : Y → X → ℝ} {ρ : ℝ} (h : MeanZeroBound μ ν K ρ)
    (hμ : Palette.IsProbabilityWeight μ) (hν : Palette.IsProbabilityWeight ν)
    (hK : Stationary μ ν K) (f : X → ℝ) (g : Y → ℝ)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    (hg0 : ∀ y, 0 ≤ g y) (hg1 : ∀ y, g y ≤ 1)
    (hzero : mean ν (fun y => apply μ K f y * g y) = 0) :
    mean μ f * mean ν g ≤ ρ ^ 2 := by
  have hf : 0 ≤ mean μ f := Finset.sum_nonneg (fun x _ => mul_nonneg (hμ.1 x) (hf0 x))
  have hg : 0 ≤ mean ν g := Finset.sum_nonneg (fun y _ => mul_nonneg (hν.1 y) (hg0 y))
  have hvar := h.variance_le_mean hμ hK f hf0 hf1
  have hgn := normSq_le_mean_of_unit_interval hν.1 hg0 hg1
  have hcs := inner_sq_le hν.1 g (fun y => apply μ K f y - mean μ f)
  have he : inner ν g (fun y => apply μ K f y - mean μ f) =
      -(mean μ f * mean ν g) := by
    calc
      _ = mean ν (fun y => apply μ K f y * g y - mean μ f * g y) := by
        unfold inner mean
        apply Finset.sum_congr rfl
        intro y _
        ring
      _ = _ := by rw [mean_sub, mean_const_mul, hzero, zero_sub]
  rw [he, neg_sq] at hcs
  have hproduct : normSq ν g * normSq ν (fun y => apply μ K f y - mean μ f) ≤
      mean ν g * (ρ ^ 2 * mean μ f) :=
    mul_le_mul hgn hvar (normSq_nonneg hν.1 _) hg
  have hquad : (mean μ f * mean ν g) ^ 2 ≤
      ρ ^ 2 * (mean μ f * mean ν g) := by
    nlinarith only [hcs.trans hproduct]
  by_cases hz : mean μ f * mean ν g = 0
  · rw [hz]
    exact sq_nonneg ρ
  · have hpos := lt_of_le_of_ne (mul_nonneg hf hg) (Ne.symm hz)
    exact (mul_le_mul_iff_of_pos_right hpos).mp (by
      simpa only [pow_two] using hquad)

end SingletonTransfer.WeightedChannel
