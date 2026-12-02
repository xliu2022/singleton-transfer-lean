module

public import SingletonTransfer.Regularity.UnaryRepresentativeWeights
public import SingletonTransfer.Regularity.EnergyTransfer

/-!
# Actual errors observed by coarse-cell representatives

Irregular product cells have exactly their bad-mass probability. The
coarse/fine density change is controlled by the actual energy gap, and
small fine cells carry at most their number times the mass cutoff. These
are the three concrete terms used in the representative selection.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.UnaryPartition

open scoped BigOperators
open WeightedKernel Reduced.Sampling

universe u v w

attribute [local instance] Classical.propDecidable

variable {X : Type u} [Fintype X] {J : Type v} [Fintype J] [DecidableEq J]

/-- Absolute change of the actual density at an actual tuple. -/
def densityChange (P Q : UnaryPartition X) (E : Finset (J → X)) (x : J → X) : ℝ :=
  |relativeDensity E (labelCell (Q.profile J) (Q.profile J x)) -
    relativeDensity E (labelCell (P.profile J) (P.profile J x))|

theorem densityChange_nonneg (P Q : UnaryPartition X) (E : Finset (J → X))
    (x : J → X) : 0 ≤ densityChange P Q E x := abs_nonneg _

/-- Indicator of the actual fine product cell failing rectangle regularity. -/
def irregularValue (Q : UnaryPartition X) (E : Finset (J → X)) (δ : ℝ)
    (x : J → X) : ℝ := if Q.profile J x ∈ Q.badProfiles E δ then 1 else 0

theorem irregularValue_nonneg (Q : UnaryPartition X) (E : Finset (J → X))
    (δ : ℝ) (x : J → X) : 0 ≤ Q.irregularValue E δ x := by
  dsimp only [irregularValue]
  split_ifs <;> norm_num

/-- The irregular indicator has exactly the actual bad-cell probability. -/
theorem mean_irregularValue (Q : UnaryPartition X) (E : Finset (J → X)) (δ : ℝ) :
    mean (uniformWeight (J → X)) (Q.irregularValue E δ) = Q.badMass E δ := by
  have h := mean_pushWeight (Q.profile J) (uniformWeight (J → X))
    (indicator (Q.badProfiles E δ))
  rw [mean_indicator] at h
  have heq : Q.irregularValue E δ = indicator (Q.badProfiles E δ) ∘ Q.profile J := by
    funext x
    by_cases hx : Q.profile J x ∈ Q.badProfiles E δ <;>
      simp only [irregularValue, indicator, Function.comp_apply, hx, ite_true, ite_false]
  rw [heq]
  exact h.symm

/-- Fine cells below a prescribed probability cutoff. -/
def smallCellValue (Q : UnaryPartition X) (α : ℝ) (x : X) : ℝ :=
  if Q.labelMass (Q.label x) < α then 1 else 0

theorem smallCellValue_nonneg (Q : UnaryPartition X) (α : ℝ) (x : X) :
    0 ≤ Q.smallCellValue α x := by
  dsimp only [smallCellValue]
  split_ifs <;> norm_num

/-- Every small cell contributes less than its cutoff to the actual mass. -/
theorem mean_smallCellValue_le (Q : UnaryPartition X) {α : ℝ} (hα : 0 ≤ α) :
    mean (uniformWeight X) (Q.smallCellValue α) ≤ (Q.size : ℝ) * α := by
  let S : Finset (Fin Q.size) := Finset.univ.filter fun a => Q.labelMass a < α
  have heq : mean (uniformWeight X) (Q.smallCellValue α) = mass Q.labelMass S := by
    rw [← mean_indicator]
    change mean (uniformWeight X) (Q.smallCellValue α) =
      mean (Palette.pushWeight Q.label (uniformWeight X)) (indicator S)
    rw [mean_pushWeight]
    congr 1
    funext x
    simp only [smallCellValue, indicator, S, Finset.mem_filter, Finset.mem_univ,
      true_and, Function.comp_apply]
  rw [heq]
  calc
    _ ≤ ∑ _a ∈ S, α := Finset.sum_le_sum fun a ha => (Finset.mem_filter.mp ha).2.le
    _ = (S.card : ℝ) * α := by simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Q.size : ℝ) * α := mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (by simpa only [Fintype.card_fin] using Finset.card_le_univ S)) hα

variable [Nonempty X]

/-- The conditional average equals the actual density of its product cell. -/
theorem conditionalAverage_profile_eq (P : UnaryPartition X) (E : Finset (J → X))
    (x : J → X) :
    conditionalAverage (uniformWeight (J → X)) (P.profile J) (indicator E) x =
      relativeDensity E (labelCell (P.profile J) (P.profile J x)) := by
  rw [conditionalAverage, cellAverage_uniform_indicator]

/-- One actual density-change mean is controlled by its energy increment. -/
theorem Refines.mean_densityChange_le {P Q : UnaryPartition X} (hQP : Q.Refines P)
    (E : Finset (J → X)) {η : ℝ} (hη : 0 ≤ η)
    (hgap : Q.profileEnergy E - P.profileEnergy E ≤ η ^ 2) :
    mean (uniformWeight (J → X)) (densityChange P Q E) ≤ η := by
  have h := mean_abs_average_change_le_of_gap isProbabilityWeight_uniformWeight
    (P.profile J) (Q.profile J) (indicator E) (hQP.profile_factors J) hη hgap
  have heq : densityChange P Q E = fun x =>
      |conditionalAverage (uniformWeight (J → X)) (Q.profile J) (indicator E) x -
        conditionalAverage (uniformWeight (J → X)) (P.profile J) (indicator E) x| := by
    funext x
    rw [conditionalAverage_profile_eq, conditionalAverage_profile_eq]
    rfl
  rw [heq]
  exact h

variable {C : Type w} [Fintype C]

omit [Nonempty X] in
/-- A component gap is at most the total nonnegative family gap. -/
theorem Refines.profileEnergy_gap_le_family {P Q : UnaryPartition X} (hQP : Q.Refines P)
    (E : C → Finset (J → X)) (c : C) :
    Q.profileEnergy (E c) - P.profileEnergy (E c) ≤ Q.familyEnergy E - P.familyEnergy E := by
  have h := hQP.familyEnergy_increment_of_profile E c
    (γ := Q.profileEnergy (E c) - P.profileEnergy (E c)) (by linarith)
  linarith only [h]

/-- The total mean density error is bounded before every partition size. -/
theorem Refines.sum_mean_densityChange_le {P Q : UnaryPartition X} (hQP : Q.Refines P)
    (E : C → Finset (J → X)) {η : ℝ} (hη : 0 ≤ η)
    (hgap : Q.familyEnergy E - P.familyEnergy E ≤ η ^ 2) :
    (∑ c, mean (uniformWeight (J → X)) (densityChange P Q (E c))) ≤
      (Fintype.card C : ℝ) * η := by
  calc
    _ ≤ ∑ _c : C, η := Finset.sum_le_sum fun c _ =>
      hQP.mean_densityChange_le (E c) hη ((hQP.profileEnergy_gap_le_family E c).trans hgap)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Coarse labels that retain the prescribed positive mass. -/
def goodLabels (P : UnaryPartition X) (κ : ℝ) : Finset (Fin P.size) :=
  Finset.univ.filter fun a => κ ≤ P.labelMass a

omit [Nonempty X] in
@[simp] theorem mem_goodLabels (P : UnaryPartition X) (κ : ℝ) (a : Fin P.size) :
    a ∈ P.goodLabels κ ↔ κ ≤ P.labelMass a := by
  simp only [goodLabels, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Distinct active coarse coordinates give the legal template profiles. -/
def goodProfiles (P : UnaryPartition X) (J : Type v) [Fintype J] [DecidableEq J]
    (κ : ℝ) : Finset (J → Fin P.size) :=
  Finset.univ.filter fun a => Function.Injective a ∧ ∀ i, κ ≤ P.labelMass (a i)

omit [Nonempty X] in
@[simp] theorem mem_goodProfiles (P : UnaryPartition X) (κ : ℝ) (a : J → Fin P.size) :
    a ∈ P.goodProfiles J κ ↔ Function.Injective a ∧ ∀ i, κ ≤ P.labelMass (a i) := by
  simp only [goodProfiles, Finset.mem_filter, Finset.mem_univ, true_and]

omit [Nonempty X] in
/-- Every good profile has a definite actual coarse product mass. -/
theorem goodProfile_weight_ge (P : UnaryPartition X) {κ : ℝ} (hκ : 0 ≤ κ)
    {a : J → Fin P.size} (ha : a ∈ P.goodProfiles J κ) :
    κ ^ Fintype.card J ≤ ∏ i, P.labelMass (a i) := by
  have heach := (P.mem_goodProfiles κ a).mp ha |>.2
  calc
    _ = ∏ _i : J, κ := by simp only [Finset.prod_const, Finset.card_univ]
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => hκ) (fun i _ => heach i)

end SingletonTransfer.Regularity.UnaryPartition
