module

public import SingletonTransfer.Regularity.UnaryCellWeights
public import SingletonTransfer.Weighted.IndependentMarginals

/-!
# Independent representatives of the actual coarse vertex cells

Unused coarse labels receive the ambient uniform law and carry zero coarse
mass. Every nonempty cell receives its exact conditional uniform law.
Summing weighted observations over any injective family of coarse profiles
is bounded by the actual ambient expectation, with no factor for the number
of partition cells.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.UnaryPartition

open scoped BigOperators
open WeightedKernel Reduced.Sampling

universe u v

attribute [local instance] Classical.propDecidable

theorem mean_finset_sum {A : Type u} {B : Type v} [Fintype A]
    (μ : A → ℝ) (S : Finset B) (f : B → A → ℝ) :
    mean μ (fun x => ∑ b ∈ S, f b x) = ∑ b ∈ S, mean μ (f b) := by
  simp only [mean, Finset.mul_sum]
  rw [Finset.sum_comm]

variable {X : Type u} [Fintype X]

/-- Actual uniform probability of a unary partition label. -/
def labelMass (P : UnaryPartition X) (a : Fin P.size) : ℝ :=
  cellMass (uniformWeight X) P.label a

theorem labelMass_nonneg (P : UnaryPartition X) (a : Fin P.size) :
    0 ≤ P.labelMass a := cellMass_nonneg (fun x => by dsimp [uniformWeight]; positivity) _ _

theorem labelMass_eq (P : UnaryPartition X) (a : Fin P.size) :
    P.labelMass a = ((labelCell P.label a).card : ℝ) / Fintype.card X := cellMass_uniform _ _

/-- Exact cancellation of conditioning by the actual cell probability. -/
theorem labelMass_mul_cellWeight (P : UnaryPartition X) (a : Fin P.size) (x : X) :
    P.labelMass a * P.cellWeight a x =
      uniformWeight X x * indicator (labelCell P.label a) x := by
  by_cases hx : P.label x = a
  · have hcard : ((labelCell P.label a).card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨x, (mem_labelCell _ _ _).mpr hx⟩).ne'
    simp only [labelMass_eq, cellWeight, hx, ite_true, indicator, mem_labelCell,
      mul_one, uniformWeight, div_eq_mul_inv, one_mul]
    rw [mul_right_comm, mul_inv_cancel₀ hcard, one_mul]
  · simp only [cellWeight, hx, ite_false, mul_zero, indicator, mem_labelCell]

/-- A probability law for every coarse label, including unused labels. -/
def representativeWeight (P : UnaryPartition X) (a : Fin P.size) : X → ℝ :=
  if (labelCell P.label a).Nonempty then P.cellWeight a else uniformWeight X

theorem representativeWeight_of_nonempty (P : UnaryPartition X) (a : Fin P.size)
    (ha : (labelCell P.label a).Nonempty) : P.representativeWeight a = P.cellWeight a :=
  ite_eq_left ha

/-- Empty cells have zero prefactor, so the same cancellation identity holds. -/
theorem labelMass_mul_representativeWeight (P : UnaryPartition X)
    (a : Fin P.size) (x : X) :
    P.labelMass a * P.representativeWeight a x =
      uniformWeight X x * indicator (labelCell P.label a) x := by
  by_cases ha : (labelCell P.label a).Nonempty
  · rw [representativeWeight_of_nonempty P a ha]
    exact P.labelMass_mul_cellWeight a x
  · have he : labelCell P.label a = ∅ := Finset.not_nonempty_iff_eq_empty.mp ha
    rw [labelMass_eq, he, Finset.card_empty, Nat.cast_zero, zero_div, zero_mul]
    simp only [indicator, Finset.notMem_empty, ite_false, mul_zero]

variable [Nonempty X]

theorem isProbabilityWeight_labelMass (P : UnaryPartition X) :
    Palette.IsProbabilityWeight P.labelMass :=
  isProbabilityWeight_uniformWeight.pushWeight P.label

theorem isProbabilityWeight_representativeWeight (P : UnaryPartition X) (a : Fin P.size) :
    Palette.IsProbabilityWeight (P.representativeWeight a) := by
  by_cases ha : (labelCell P.label a).Nonempty
  · rw [representativeWeight_of_nonempty P a ha]
    exact P.isProbabilityWeight_cellWeight a ha
  · simp only [representativeWeight, ha, ite_false]
    exact isProbabilityWeight_uniformWeight

theorem cell_nonempty_of_labelMass_pos (P : UnaryPartition X) (a : Fin P.size)
    (ha : 0 < P.labelMass a) : (labelCell P.label a).Nonempty := by
  apply Finset.card_pos.mp
  rw [labelMass_eq] at ha
  have hc : (0 : ℝ) < (labelCell P.label a).card :=
    (div_pos_iff_of_pos_right (Nat.cast_pos.mpr Fintype.card_pos)).mp ha
  exact_mod_cast hc

/-- Positive representative draws respect every coarse cell of positive mass. -/
theorem label_eq_of_representativeWeight_pos (P : UnaryPartition X) (a : Fin P.size)
    (ha : 0 < P.labelMass a) {x : X} (hx : 0 < P.representativeWeight a x) :
    P.label x = a := by
  rw [representativeWeight_of_nonempty P a (P.cell_nonempty_of_labelMass_pos a ha)] at hx
  exact P.label_eq_of_cellWeight_pos a hx

variable {J : Type v} [Fintype J] [DecidableEq J]

omit [Nonempty X] in
/-- Joint conditioning cancels by the exact coarse product mass. -/
theorem prod_labelMass_mul_pi_representativeWeight (P : UnaryPartition X)
    (a : J → Fin P.size) (x : J → X) :
    (∏ i, P.labelMass (a i)) * piWeight (fun i => P.representativeWeight (a i)) x =
      uniformWeight (J → X) x * indicator (labelCell (P.profile J) a) x := by
  have hprod : (∏ i, P.labelMass (a i)) * piWeight (fun i => P.representativeWeight (a i)) x =
      (∏ i, uniformWeight X (x i)) * ∏ i, indicator (labelCell P.label (a i)) (x i) := by
    rw [piWeight, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => P.labelMass_mul_representativeWeight (a i) (x i)
  rw [hprod]
  have hw : (∏ i, uniformWeight X (x i)) = uniformWeight (J → X) x :=
    congrFun (pi_uniformWeight (X := fun _ : J => X)) x
  rw [hw]
  congr 1
  simp only [indicator, mem_labelCell, Fintype.prod_ite_zero, Finset.prod_const_one,
    profile, funext_iff]

/-- Weighted product observations of an injective coarse profile are
exactly the corresponding ambient-cell integral. -/
theorem mean_representative_profile (P : UnaryPartition X)
    (a : J → Fin P.size) (ha : Function.Injective a) (g : (J → X) → ℝ) :
    mean (piWeight P.representativeWeight)
      (fun σ => (∏ i, P.labelMass (a i)) * g (σ ∘ a)) =
      mean (uniformWeight (J → X))
        (fun x => indicator (labelCell (P.profile J) a) x * g x) := by
  rw [mean_const_mul,
    mean_restrict_injective P.representativeWeight P.isProbabilityWeight_representativeWeight a ha]
  unfold mean
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [← mul_assoc, prod_labelMass_mul_pi_representativeWeight]
  ring

/-- A family of injective profile observations pays only the actual
ambient expectation, without a factor for the number of coarse cells. -/
theorem mean_representative_sum_le (P : UnaryPartition X)
    (T : Finset (J → Fin P.size)) (hT : ∀ a ∈ T, Function.Injective a)
    (g : (J → X) → ℝ) (hg : ∀ x, 0 ≤ g x) :
    mean (piWeight P.representativeWeight)
      (fun σ => ∑ a ∈ T, (∏ i, P.labelMass (a i)) * g (σ ∘ a)) ≤
      mean (uniformWeight (J → X)) g := by
  rw [mean_finset_sum (piWeight P.representativeWeight) T (fun a σ => (∏ i, P.labelMass (a i)) * g (σ ∘ a))]
  have heq : (∑ a ∈ T, mean (piWeight P.representativeWeight)
      (fun σ => (∏ i, P.labelMass (a i)) * g (σ ∘ a))) =
      ∑ a ∈ T, mean (uniformWeight (J → X))
        (fun x => indicator (labelCell (P.profile J) a) x * g x) :=
    Finset.sum_congr rfl fun a ha => P.mean_representative_profile a (hT a ha) g
  rw [heq, ← mean_finset_sum (uniformWeight (J → X)) T (fun a x => indicator (labelCell (P.profile J) a) x * g x)]
  apply mean_mono (isProbabilityWeight_uniformWeight (V := J → X)).1
  intro x
  rw [← Finset.sum_mul]
  have hsum : (∑ a ∈ T, indicator (labelCell (P.profile J) a) x) ≤ 1 := by
    simp only [indicator, mem_labelCell]
    rw [Finset.sum_ite_eq]
    split_ifs <;> norm_num
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hsum (hg x)

/-- The one-variable version also applies to any selected set of coarse cells. -/
theorem mean_representative_unary_sum_le (P : UnaryPartition X)
    (T : Finset (Fin P.size)) (g : X → ℝ) (hg : ∀ x, 0 ≤ g x) :
    mean (piWeight P.representativeWeight)
      (fun σ => ∑ a ∈ T, P.labelMass a * g (σ a)) ≤ mean (uniformWeight X) g := by
  have hentry (a : Fin P.size) :
      mean (piWeight P.representativeWeight) (fun σ => P.labelMass a * g (σ a)) =
        mean (uniformWeight X) (fun x => indicator (labelCell P.label a) x * g x) := by
    rw [mean_const_mul, mean_coordinate_lift P.isProbabilityWeight_representativeWeight a g]
    unfold mean
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [← mul_assoc, labelMass_mul_representativeWeight]
    ring
  rw [mean_finset_sum (piWeight P.representativeWeight) T (fun a σ => P.labelMass a * g (σ a))]
  simp_rw [hentry]
  rw [← mean_finset_sum (uniformWeight X) T (fun a x => indicator (labelCell P.label a) x * g x)]
  apply mean_mono (isProbabilityWeight_uniformWeight (V := X)).1
  intro x
  rw [← Finset.sum_mul]
  have hsum : (∑ a ∈ T, indicator (labelCell P.label a) x) ≤ 1 := by
    simp only [indicator, mem_labelCell]
    rw [Finset.sum_ite_eq]
    split_ifs <;> norm_num
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hsum (hg x)

end SingletonTransfer.Regularity.UnaryPartition
