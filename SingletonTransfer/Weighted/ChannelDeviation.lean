module

public import SingletonTransfer.Weighted.RectangularKernel
public import SingletonTransfer.Weighted.BoxMean

/-! # Actual event and lower-tail estimates for finite stationary channels -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.WeightedChannel

open scoped BigOperators
open WeightedKernel

universe u v

variable {X : Type u} {Y : Type v} [Fintype X] [Fintype Y]

theorem normSq_centered {μ : X → ℝ} (hμ : Palette.IsProbabilityWeight μ) (f : X → ℝ) :
    normSq μ (fun x => f x - mean μ f) = normSq μ f - (mean μ f) ^ 2 := by
  have he (x : X) : μ x * (f x - mean μ f) ^ 2 =
      μ x * (f x) ^ 2 - 2 * mean μ f * (μ x * f x) + (mean μ f) ^ 2 * μ x := by ring
  simp only [normSq, he, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, hμ.2, mul_one]
  change normSq μ f - 2 * mean μ f * mean μ f + mean μ f ^ 2 = _
  unfold normSq
  ring

theorem normSq_le_mean_of_unit_interval {μ : X → ℝ} (hμ : ∀ x, 0 ≤ μ x)
    {f : X → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) :
    normSq μ f ≤ mean μ f := by
  apply Finset.sum_le_sum
  intro x _
  exact mul_le_mul_of_nonneg_left (by nlinarith [hf0 x, hf1 x]) (hμ x)

theorem MeanZeroBound.variance_le {μ : X → ℝ} {ν : Y → ℝ} {K : Y → X → ℝ} {ρ : ℝ}
    (h : MeanZeroBound μ ν K ρ) (hμ : Palette.IsProbabilityWeight μ)
    (hK : Stationary μ ν K) (f : X → ℝ) :
    normSq ν (fun y => apply μ K f y - mean μ f) ≤
      ρ ^ 2 * (normSq μ f - (mean μ f) ^ 2) := by
  have hf : mean μ (fun x => f x - mean μ f) = 0 := by
    rw [mean_sub_const_eq hμ]
    exact sub_self _
  have hh := h (fun x => f x - mean μ f) hf
  have hop : apply μ K (fun x => f x - mean μ f) =
      fun y => apply μ K f y - mean μ f := funext (hK.apply_sub_const f _)
  rw [hop, normSq_centered hμ] at hh
  exact hh

theorem MeanZeroBound.variance_le_mean {μ : X → ℝ} {ν : Y → ℝ}
    {K : Y → X → ℝ} {ρ : ℝ} (h : MeanZeroBound μ ν K ρ)
    (hμ : Palette.IsProbabilityWeight μ) (hK : Stationary μ ν K)
    (f : X → ℝ) (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) :
    normSq ν (fun y => apply μ K f y - mean μ f) ≤ ρ ^ 2 * mean μ f := by
  apply (h.variance_le hμ hK f).trans
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg ρ)
  exact (sub_le_self _ (sq_nonneg _)).trans (normSq_le_mean_of_unit_interval hμ.1 hf0 hf1)

/-- Correlation with the indicator of any actual event, in squared form. -/
theorem MeanZeroBound.event_deviation_sq_le {μ : X → ℝ} {ν : Y → ℝ}
    {K : Y → X → ℝ} {ρ : ℝ} (h : MeanZeroBound μ ν K ρ)
    (hμ : Palette.IsProbabilityWeight μ) (hν : ∀ y, 0 ≤ ν y)
    (hK : Stationary μ ν K) (f : X → ℝ)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) (E : Finset Y) :
    (inner ν (indicator E) (fun y => apply μ K f y - mean μ f)) ^ 2 ≤
      mass ν E * (ρ ^ 2 * mean μ f) := by
  have hh := inner_sq_le hν (indicator E) (fun y => apply μ K f y - mean μ f)
  have he : normSq ν (indicator E) = mass ν E := by
    unfold normSq
    simp only [indicator_sq]
    exact mean_indicator ν E
  rw [he] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left
    (h.variance_le_mean hμ hK f hf0 hf1) (mass_nonneg hν E))

theorem event_mass_mul_sq_le_normSq {ν : Y → ℝ} (hν : ∀ y, 0 ≤ ν y)
    (g : Y → ℝ) (E : Finset Y) {t : ℝ}
    (hE : ∀ y ∈ E, t ^ 2 ≤ (g y) ^ 2) :
    mass ν E * t ^ 2 ≤ normSq ν g := by
  rw [mass, Finset.sum_mul]
  calc
    (∑ y ∈ E, ν y * t ^ 2) ≤ ∑ y ∈ E, ν y * (g y) ^ 2 :=
      Finset.sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (hE y hy) (hν y)
    _ ≤ normSq ν g := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ E)
      (fun y _ _ => mul_nonneg (hν y) (sq_nonneg _))

/-- An actual conditional section has less than half its original mean only
on an event of mass at most `4ρ² / mean f`. -/
theorem MeanZeroBound.lower_tail_mass_le {μ : X → ℝ} {ν : Y → ℝ}
    {K : Y → X → ℝ} {ρ : ℝ} (h : MeanZeroBound μ ν K ρ)
    (hμ : Palette.IsProbabilityWeight μ) (hν : ∀ y, 0 ≤ ν y)
    (hK : Stationary μ ν K) (f : X → ℝ)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) (hs : 0 < mean μ f) :
    mass ν (Finset.univ.filter (fun y => apply μ K f y < mean μ f / 2)) ≤
      4 * ρ ^ 2 / mean μ f := by
  classical
  let E := Finset.univ.filter (fun y => apply μ K f y < mean μ f / 2)
  have ht : mass ν E * (mean μ f / 2) ^ 2 ≤
      normSq ν (fun y => apply μ K f y - mean μ f) := by
    apply event_mass_mul_sq_le_normSq hν
    intro y hy
    have hy' := (Finset.mem_filter.mp hy).2
    nlinarith [sq_nonneg (apply μ K f y - mean μ f / 2)]
  have hv := h.variance_le_mean hμ hK f hf0 hf1
  apply (le_div_iff₀ hs).2
  have hh : (mass ν E * mean μ f) * mean μ f ≤ (4 * ρ ^ 2) * mean μ f := by
    nlinarith only [ht, hv]
  exact (mul_le_mul_iff_of_pos_right hs).mp hh

end SingletonTransfer.WeightedChannel
