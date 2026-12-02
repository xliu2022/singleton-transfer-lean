module

public import SingletonTransfer.Regularity.UnaryProductPartition
public import SingletonTransfer.Regularity.CellEnergy
public import SingletonTransfer.Regularity.FaceRegularityBound

/-!
# Relative rectangle regularity through genuine unary refinements

A failed product cell supplies a large rectangular witness. Recording all
its unary sides for every bad cell gives an actual common vertex partition
with energy gain at least the fourth power of the requested error whenever
the bad product cells have at least that total probability.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.UnaryPartition

open scoped BigOperators
open WeightedKernel Reduced.Sampling

universe u v w

attribute [local instance] Classical.propDecidable

variable {X : Type u} {J : Type v} [Fintype X] [Fintype J] [DecidableEq J]

/-- Energy of the conditional edge density on the actual product cells. -/
def profileEnergy (P : UnaryPartition X) (E : Finset (J → X)) : ℝ :=
  partitionEnergy (uniformWeight (J → X)) (P.profile J) (indicator E)

/-- Product cells failing relative regularity against arbitrary rectangles. -/
def badProfiles (P : UnaryPartition X) (E : Finset (J → X)) (δ : ℝ) :
    Finset (J → Fin P.size) :=
  Finset.univ.filter fun a => ¬ RegularOn E (labelCell (P.profile J) a)
    RectangleTest (relativeDensity E (labelCell (P.profile J) a)) δ

@[simp] theorem mem_badProfiles (P : UnaryPartition X) (E : Finset (J → X))
    (δ : ℝ) (a : J → Fin P.size) :
    a ∈ P.badProfiles E δ ↔ ¬ RegularOn E (labelCell (P.profile J) a)
      RectangleTest (relativeDensity E (labelCell (P.profile J) a)) δ := by
  simp only [badProfiles, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Probability that an actual tuple lies in a bad product cell. -/
def badMass (P : UnaryPartition X) (E : Finset (J → X)) (δ : ℝ) : ℝ :=
  ∑ a ∈ P.badProfiles E δ, cellMass (uniformWeight (J → X)) (P.profile J) a

theorem badMass_nonneg (P : UnaryPartition X) (E : Finset (J → X)) (δ : ℝ) :
    0 ≤ P.badMass E δ := by
  apply Finset.sum_nonneg
  intro a _
  apply cellMass_nonneg
  intro x
  exact div_nonneg zero_le_one (Nat.cast_nonneg _)

theorem profileEnergy_nonneg (P : UnaryPartition X) (E : Finset (J → X)) :
    0 ≤ P.profileEnergy E := by
  apply partitionEnergy_nonneg
  intro x
  exact div_nonneg zero_le_one (Nat.cast_nonneg _)

variable [Nonempty X]

theorem profileEnergy_le_one (P : UnaryPartition X) (E : Finset (J → X)) :
    P.profileEnergy E ≤ 1 := by
  apply partitionEnergy_le_one isProbabilityWeight_uniformWeight
  intro x
  by_cases hx : x ∈ E <;> simp [indicator, hx]

omit [Nonempty X] in
theorem Refines.profileEnergy_mono {P Q : UnaryPartition X} (hQP : Q.Refines P)
    (E : Finset (J → X)) : P.profileEnergy E ≤ Q.profileEnergy E := by
  apply partitionEnergy_mono _ (P.profile J) (Q.profile J) (indicator E)
    (hQP.profile_factors J)
  intro x
  exact div_nonneg zero_le_one (Nat.cast_nonneg _)

/-- A bad-cell mass at least δ forces a genuine unary energy increment. -/
theorem exists_regularity_step (P : UnaryPartition X) (E : Finset (J → X))
    {δ : ℝ} (hδ : 0 < δ) (hbad : δ ≤ P.badMass E δ) :
    ∃ Q : UnaryPartition X, Q.Refines P ∧
      Q.size ≤ P.size * 2 ^ (P.size ^ Fintype.card J * Fintype.card J) ∧
      P.profileEnergy E + δ ^ 4 ≤ Q.profileEnergy E := by
  let μ := uniformWeight (J → X)
  let f := indicator E
  let B := P.badProfiles E δ
  have hex (a : J → Fin P.size) :
      ∃ Z : J → Finset X, ∀ ha : a ∈ B,
        δ * cellMass μ (P.profile J) a ≤
          mass μ (Fintype.piFinset Z ∩ labelCell (P.profile J) a) ∧
        δ * mass μ (Fintype.piFinset Z ∩ labelCell (P.profile J) a) ≤
          |inner μ (fun x => f x - conditionalAverage μ (P.profile J) f x)
            (indicator (Fintype.piFinset Z ∩ labelCell (P.profile J) a))| := by
    by_cases ha : a ∈ B
    · obtain ⟨W, ⟨Z, hZ⟩, hW, hsize, hdisc⟩ :=
        exists_uniform_cell_witness (P.profile J) E a RectangleTest
          ((P.mem_badProfiles E δ a).mp ha)
      have heq : Fintype.piFinset Z ∩ labelCell (P.profile J) a = W := by
        rw [hZ]
        exact Finset.inter_eq_left.mpr hW
      refine ⟨Z, fun _ => ?_⟩
      rw [heq]
      exact ⟨hsize, hdisc⟩
    · exact ⟨fun _ => ∅, fun h => (ha h).elim⟩
  let Z := fun a => Classical.choose (hex a)
  have hZ (a : J → Fin P.size) := Classical.choose_spec (hex a)
  let W (a : J → Fin P.size) := Fintype.piFinset (Z a) ∩ labelCell (P.profile J) a
  let Q := P.refineWitnessFamily Z
  have hQP : Q.Refines P := P.refineWitnessFamily_refines Z
  refine ⟨Q, hQP, ?_, ?_⟩
  · rw [refineWitnessFamily_size]
    simp only [Fintype.card_fun, Fintype.card_fin, le_refl]
  · have hsupport (a : J → Fin P.size) (x : J → X) (hx : x ∈ W a) :
        P.profile J x = a := (mem_labelCell _ _ _).mp (Finset.mem_inter.mp hx).2
    have hmeas (a : J → Fin P.size) (_ha : a ∈ B) :
        (indicator (W a)).FactorsThrough (Q.profile J) :=
      P.witness_inter_cell_indicator_factors_profile Z a a
    have hμ : Palette.IsProbabilityWeight μ := isProbabilityWeight_uniformWeight
    exact cell_witness_energy_increment_of_mass hμ.1 (P.profile J) (Q.profile J) f
      (hQP.profile_factors J) W hsupport B hmeas hδ.le
      (fun a ha => (hZ a ha).1) (fun a ha => (hZ a ha).2) hbad

variable {C : Type w} [Fintype C]

/-- One bounded potential handles every relation type on the same vertices. -/
def familyEnergy (P : UnaryPartition X) (E : C → Finset (J → X)) : ℝ :=
  ∑ c, P.profileEnergy (E c)

omit [Nonempty X] in
theorem familyEnergy_nonneg (P : UnaryPartition X) (E : C → Finset (J → X)) :
    0 ≤ P.familyEnergy E := Finset.sum_nonneg fun c _ => P.profileEnergy_nonneg (E c)

theorem familyEnergy_le_card (P : UnaryPartition X) (E : C → Finset (J → X)) :
    P.familyEnergy E ≤ Fintype.card C := by
  calc
    _ ≤ ∑ _c : C, (1 : ℝ) := Finset.sum_le_sum fun c _ => P.profileEnergy_le_one (E c)
    _ = _ := by simp

omit [Nonempty X] in
theorem Refines.familyEnergy_increment_of_profile {P Q : UnaryPartition X}
    (hQP : Q.Refines P) (E : C → Finset (J → X)) (c : C) {γ : ℝ}
    (hstep : P.profileEnergy (E c) + γ ≤ Q.profileEnergy (E c)) :
    P.familyEnergy E + γ ≤ Q.familyEnergy E := by
  have hmono (d : C) : 0 ≤ Q.profileEnergy (E d) - P.profileEnergy (E d) :=
    sub_nonneg.mpr (hQP.profileEnergy_mono (E d))
  have hsum := Finset.single_le_sum (fun d (_ : d ∈ Finset.univ) => hmono d)
    (Finset.mem_univ c)
  rw [Finset.sum_sub_distrib] at hsum
  change Q.profileEnergy (E c) - P.profileEnergy (E c) ≤
    Q.familyEnergy E - P.familyEnergy E at hsum
  linarith only [hstep, hsum]

end SingletonTransfer.Regularity.UnaryPartition
