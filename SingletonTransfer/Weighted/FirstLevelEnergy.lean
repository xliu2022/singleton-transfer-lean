module

public import SingletonTransfer.Weighted.IndependentMoments
public import SingletonTransfer.Weighted.ChannelCenteredNorm

/-! # The actual sum of coordinate variances -/

@[expose] public section

namespace SingletonTransfer.WeightedKernel

open scoped BigOperators

universe u v

variable {ι : Type u} [Fintype ι] [DecidableEq ι]
variable {X : ι → Type v} [∀ i, Fintype (X i)]

def firstEnergy (μ : ∀ i, X i → ℝ) (f : (∀ i, X i) → ℝ) : ℝ :=
  ∑ i, normSq (μ i) (firstLevel μ f i)

theorem firstEnergy_eq_normSq {μ : ∀ i, X i → ℝ}
    (hμ : ∀ i, Palette.IsProbabilityWeight (μ i)) (f : (∀ i, X i) → ℝ) :
    firstEnergy μ f = normSq (piWeight μ) (firstLevelSum μ f) :=
  (normSq_coordinateSum_eq hμ (mean_firstLevel hμ f)).symm

theorem firstEnergy_nonneg {μ : ∀ i, X i → ℝ}
    (hμ : ∀ i x, 0 ≤ μ i x) (f : (∀ i, X i) → ℝ) : 0 ≤ firstEnergy μ f :=
  Finset.sum_nonneg (fun i _ => normSq_nonneg (hμ i) _)

theorem firstLevel_add (μ : ∀ i, X i → ℝ) (f g : (∀ i, X i) → ℝ) (i : ι) (a : X i) :
    firstLevel μ (fun x => f x + g x) i a = firstLevel μ f i a + firstLevel μ g i a := by
  unfold firstLevel
  rw [coordinateMean_add, mean_add]
  ring

theorem firstLevel_add_const {μ : ∀ i, X i → ℝ}
    (hμ : ∀ i, Palette.IsProbabilityWeight (μ i)) (f : (∀ i, X i) → ℝ)
    (c : ℝ) (i : ι) (a : X i) :
    firstLevel μ (fun x => f x + c) i a = firstLevel μ f i a := by
  unfold firstLevel
  rw [coordinateMean_add, coordinateMean_const hμ, mean_add,
    mean_const (isProbabilityWeight_pi hμ)]
  ring

theorem firstEnergy_add_const {μ : ∀ i, X i → ℝ}
    (hμ : ∀ i, Palette.IsProbabilityWeight (μ i)) (f : (∀ i, X i) → ℝ) (c : ℝ) :
    firstEnergy μ (fun x => f x + c) = firstEnergy μ f := by
  unfold firstEnergy normSq
  simp only [firstLevel_add_const hμ]

theorem firstEnergy_add_le_two {μ : ∀ i, X i → ℝ}
    (hμ : ∀ i x, 0 ≤ μ i x) (f g : (∀ i, X i) → ℝ) :
    firstEnergy μ (fun x => f x + g x) ≤ 2 * firstEnergy μ f + 2 * firstEnergy μ g := by
  unfold firstEnergy normSq
  simp only [firstLevel_add, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro a _
  have hs : (firstLevel μ f i a + firstLevel μ g i a) ^ 2 ≤
      2 * (firstLevel μ f i a) ^ 2 + 2 * (firstLevel μ g i a) ^ 2 := by
    nlinarith [sq_nonneg (firstLevel μ f i a - firstLevel μ g i a)]
  have hm := mul_le_mul_of_nonneg_left hs (hμ i a)
  nlinarith only [hm]

theorem firstLevel_coordinateSum {μ : ∀ i, X i → ℝ}
    (hμ : ∀ i, Palette.IsProbabilityWeight (μ i))
    (g : ∀ i, X i → ℝ) (i : ι) (a : X i) :
    firstLevel μ (coordinateSum g) i a = g i a - mean (μ i) (g i) := by
  unfold firstLevel coordinateSum
  rw [coordinateMean_sum, mean_sum, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single i]
  · rw [coordinateMean_lift_same hμ, mean_coordinate_lift hμ]
  · intro j _ hji
    rw [coordinateMean_lift_ne hμ hji, mean_coordinate_lift hμ, sub_self]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

/-- Changing the coordinate laws by a bounded density increases the energy
of an additive function by at most that density factor. -/
theorem firstEnergy_coordinateSum_le {μ ω : ∀ i, X i → ℝ} {C : ℝ}
    (hω : ∀ i, Palette.IsProbabilityWeight (ω i))
    (hdom : ∀ i x, ω i x ≤ C * μ i x) (g : ∀ i, X i → ℝ) :
    firstEnergy ω (coordinateSum g) ≤ C * ∑ i, normSq (μ i) (g i) := by
  unfold firstEnergy
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have he : firstLevel ω (coordinateSum g) i = fun x => g i x - mean (ω i) (g i) :=
    funext (firstLevel_coordinateSum hω g i)
  rw [he, WeightedChannel.normSq_centered (hω i)]
  have hn : normSq (ω i) (g i) ≤ C * normSq (μ i) (g i) := by
    unfold normSq
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x _
    have hm := mul_le_mul_of_nonneg_right (hdom i x) (sq_nonneg (g i x))
    simpa only [mul_assoc] using hm
  linarith [sq_nonneg (mean (ω i) (g i))]

end SingletonTransfer.WeightedKernel
