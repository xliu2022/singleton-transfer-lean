module

public import SingletonTransfer.Weighted.ChannelDeviation

/-! # Centered and uncentered squared norms of actual finite channels -/

@[expose] public section

namespace SingletonTransfer.WeightedChannel

open WeightedKernel

universe u v

theorem MeanZeroBound.normSq_apply_le_variance {X : Type u} {Y : Type v}
    [Fintype X] [Fintype Y] {μ : X → ℝ} {ν : Y → ℝ} {K : Y → X → ℝ} {ε : ℝ}
    (h : MeanZeroBound μ ν K ε) (hμ : Palette.IsProbabilityWeight μ)
    (hν : Palette.IsProbabilityWeight ν) (hK : Stationary μ ν K) (f : X → ℝ) :
    normSq ν (apply μ K f) ≤
      (mean μ f) ^ 2 + ε ^ 2 * (normSq μ f - (mean μ f) ^ 2) := by
  have hv := h.variance_le hμ hK f
  have he := normSq_centered hν (apply μ K f)
  rw [hK.mean_apply] at he
  rw [he] at hv
  linarith

theorem variance_nonneg {X : Type u} [Fintype X] {μ : X → ℝ}
    (hμ : Palette.IsProbabilityWeight μ) (f : X → ℝ) :
    0 ≤ normSq μ f - (mean μ f) ^ 2 := by
  rw [← normSq_centered hμ f]
  exact normSq_nonneg hμ.1 _

end SingletonTransfer.WeightedChannel
