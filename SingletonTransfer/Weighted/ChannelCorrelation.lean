module

public import SingletonTransfer.Weighted.ChannelDeviation

/-! # A proved bounded-function correlation estimate for finite channels -/

@[expose] public section

namespace SingletonTransfer.WeightedChannel

open scoped BigOperators
open WeightedKernel

universe u v

variable {X : Type u} {Y : Type v} [Fintype X] [Fintype Y]

theorem MeanZeroBound.correlation_abs_le {μ : X → ℝ} {ν : Y → ℝ}
    {K : Y → X → ℝ} {ρ : ℝ} (h : MeanZeroBound μ ν K ρ)
    (hμ : Palette.IsProbabilityWeight μ) (hν : Palette.IsProbabilityWeight ν)
    (hK : Stationary μ ν K) (hρ : 0 ≤ ρ)
    (f : X → ℝ) (g : Y → ℝ)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    (hg0 : ∀ y, 0 ≤ g y) (hg1 : ∀ y, g y ≤ 1) :
    |mean ν (fun y => apply μ K f y * g y) - mean μ f * mean ν g| ≤ ρ := by
  have hfm : mean μ f ≤ 1 := (mean_mono hμ.1 hf1).trans_eq (mean_const hμ 1)
  have hgm : mean ν g ≤ 1 := (mean_mono hν.1 hg1).trans_eq (mean_const hν 1)
  have hgn : normSq ν g ≤ 1 := (normSq_le_mean_of_unit_interval hν.1 hg0 hg1).trans hgm
  have hvar := (h.variance_le_mean hμ hK f hf0 hf1).trans
    (mul_le_mul_of_nonneg_left hfm (sq_nonneg ρ))
  rw [mul_one] at hvar
  have hcs := inner_sq_le hν.1 g (fun y => apply μ K f y - mean μ f)
  have hprod : normSq ν g * normSq ν (fun y => apply μ K f y - mean μ f) ≤ ρ ^ 2 := by
    calc
      _ ≤ normSq ν g * ρ ^ 2 :=
        mul_le_mul_of_nonneg_left hvar (normSq_nonneg hν.1 g)
      _ ≤ 1 * ρ ^ 2 := mul_le_mul_of_nonneg_right hgn (sq_nonneg ρ)
      _ = _ := one_mul _
  have he : inner ν g (fun y => apply μ K f y - mean μ f) =
      mean ν (fun y => apply μ K f y * g y) - mean μ f * mean ν g := by
    calc
      _ = mean ν (fun y => g y * (apply μ K f y - mean μ f)) := by
        simp only [inner, mean, mul_assoc]
      _ = mean ν (fun y => apply μ K f y * g y - mean μ f * g y) := by
        apply congrArg (mean ν)
        funext y
        ring
      _ = _ := by rw [mean_sub, mean_const_mul]
  rw [he] at hcs
  exact (sq_le_sq₀ (abs_nonneg _) hρ).mp (by simpa only [sq_abs] using hcs.trans hprod)

end SingletonTransfer.WeightedChannel
