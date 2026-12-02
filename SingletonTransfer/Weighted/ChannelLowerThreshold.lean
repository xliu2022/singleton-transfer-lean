module

public import SingletonTransfer.Weighted.ChannelDeviation

/-! # A lower-tail bound at an arbitrary positive gap from the actual mean -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.WeightedChannel

open WeightedKernel

universe u v

variable {X : Type u} {Y : Type v} [Fintype X] [Fintype Y]

theorem MeanZeroBound.lower_tail_gap_le {μ : X → ℝ} {ν : Y → ℝ}
    {K : Y → X → ℝ} {ρ a t : ℝ} (h : MeanZeroBound μ ν K ρ)
    (hμ : Palette.IsProbabilityWeight μ) (hν : ∀ y, 0 ≤ ν y)
    (hK : Stationary μ ν K) (f : X → ℝ)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    (ht : 0 < t) (hgap : a + t ≤ mean μ f) :
    mass ν (Finset.univ.filter (fun y => apply μ K f y < a)) ≤ ρ ^ 2 / t ^ 2 := by
  classical
  have hvar := (h.variance_le_mean hμ hK f hf0 hf1).trans
    (mul_le_mul_of_nonneg_left
      ((mean_mono hμ.1 hf1).trans_eq (mean_const hμ 1)) (sq_nonneg ρ))
  rw [mul_one] at hvar
  have hevent := event_mass_mul_sq_le_normSq hν
    (fun y => apply μ K f y - mean μ f)
    (Finset.univ.filter fun y => apply μ K f y < a) (t := t) (by
      intro y hy
      have hlt := (Finset.mem_filter.mp hy).2
      have hle : t ≤ mean μ f - apply μ K f y := by linarith
      have hsq := pow_le_pow_left₀ ht.le hle 2
      nlinarith only [hsq])
  exact (le_div_iff₀ (sq_pos_of_pos ht)).mpr (hevent.trans hvar)

end SingletonTransfer.WeightedChannel
