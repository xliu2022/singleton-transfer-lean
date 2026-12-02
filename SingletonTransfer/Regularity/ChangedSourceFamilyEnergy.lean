module

public import SingletonTransfer.Regularity.ChangedSourceEnergy
public import SingletonTransfer.Regularity.FamilyEnergyTransfer

/-!
# Changing actual source relations in a common face partition

The energy stability bounds are summed over the actual constituent assignment
spaces. For a colouring family, changing one assignment affects only its old
and new colour, so no colour-count multiplier occurs in the edit charge.
The same estimates compare raw gaps for any common coarse/fine pair.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.FacePartition

open scoped BigOperators symmDiff
open WeightedKernel Reduced.Sampling

universe u v w

attribute [local instance] Classical.propDecidable

variable {k : ℕ} {I : Type u} [Fintype I] [LinearOrder I]
  {V : I → Type v} [∀ i, Fintype (V i)]
  {J : Type w} [Fintype J]

/-- The sum of the actual edited fractions, one normalized assignment space
for each constituent. Each changed point is counted once here. -/
def colourEditMass
    (f g : ∀ e : Face k I, LocalVertices V e.val → J) : ℝ :=
  ∑ e : Face k I, ((changedLabels (f e) (g e)).card : ℝ) /
    Fintype.card (LocalVertices V e.val)

omit [LinearOrder I] [Fintype J] in
theorem colourEditMass_nonneg
    (f g : ∀ e : Face k I, LocalVertices V e.val → J) :
    0 ≤ colourEditMass f g :=
  Finset.sum_nonneg (fun _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

omit [Fintype I] in
/-- Actual source changes control each profile energy without a polyad-volume
condition. Empty ambient assignment spaces are included. -/
theorem abs_profileEnergy_source_sub_le (P : FacePartition k I V)
    (e : Face k I) (E F : Finset (LocalVertices V e.val)) :
    |P.profileEnergy e E - P.profileEnergy e F| ≤
      2 * (((E ∆ F).card : ℝ) / Fintype.card (LocalVertices V e.val)) := by
  exact abs_partitionEnergy_uniform_indicator_sub_le (P.profile e) E F

/-- The actual total source symmetric difference is charged once per face. -/
theorem abs_totalEnergy_source_sub_le (P : FacePartition k I V)
    (E F : ∀ e : Face k I, Finset (LocalVertices V e.val)) :
    |P.totalEnergy E - P.totalEnergy F| ≤
      2 * ∑ e : Face k I, (((E e ∆ F e).card : ℝ) /
        Fintype.card (LocalVertices V e.val)) := by
  change |(∑ e, P.profileEnergy e (E e)) - ∑ e, P.profileEnergy e (F e)| ≤ _
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (fun e _ => P.abs_profileEnergy_source_sub_le e (E e) (F e)))

/-- A simultaneous family of source relations pays its actual total edit mass. -/
theorem abs_familyEnergy_source_sub_le (P : FacePartition k I V)
    (E F : J → ∀ e : Face k I, Finset (LocalVertices V e.val)) :
    |P.familyEnergy E - P.familyEnergy F| ≤
      2 * ∑ j, ∑ e : Face k I, (((E j e ∆ F j e).card : ℝ) /
        Fintype.card (LocalVertices V e.val)) := by
  rw [familyEnergy, familyEnergy, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (fun j _ => P.abs_totalEnergy_source_sub_le (E j) (F j)))

/-- Actual recolouring costs at most four times the summed edited fraction,
with no multiplier for the number of available colours. -/
theorem abs_familyEnergy_colour_sub_le (P : FacePartition k I V)
    (f g : ∀ e : Face k I, LocalVertices V e.val → J) :
    |P.familyEnergy (fun j e => labelCell (f e) j) -
      P.familyEnergy (fun j e => labelCell (g e) j)| ≤ 4 * colourEditMass f g := by
  change |(∑ j, ∑ e, partitionEnergy (uniformWeight (LocalVertices V e.val))
      (P.profile e) (indicator (labelCell (f e) j))) -
    ∑ j, ∑ e, partitionEnergy (uniformWeight (LocalVertices V e.val))
      (P.profile e) (indicator (labelCell (g e) j))| ≤ _
  rw [← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ e, |∑ j, (partitionEnergy (uniformWeight (LocalVertices V e.val))
        (P.profile e) (indicator (labelCell (f e) j)) -
      partitionEnergy (uniformWeight (LocalVertices V e.val))
        (P.profile e) (indicator (labelCell (g e) j)))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ e, 4 * (((changedLabels (f e) (g e)).card : ℝ) /
        Fintype.card (LocalVertices V e.val)) := by
      apply Finset.sum_le_sum
      intro e _
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        (sum_abs_partitionEnergy_colour_sub_le (P.profile e) (f e) (g e))
    _ = _ := by rw [← Finset.mul_sum]; rfl

/-- A coarse/fine gap for the edited colour family is bounded by the old
source gap plus eight times the actual summed edited fraction. -/
theorem familyEnergy_gap_colour_edit_le (P Q : FacePartition k I V)
    (f g : ∀ e : Face k I, LocalVertices V e.val → J) :
    Q.familyEnergy (fun j e => labelCell (g e) j) -
        P.familyEnergy (fun j e => labelCell (g e) j) ≤
      Q.familyEnergy (fun j e => labelCell (f e) j) -
        P.familyEnergy (fun j e => labelCell (f e) j) + 8 * colourEditMass f g := by
  have hp := P.abs_familyEnergy_colour_sub_le f g
  have hq := Q.abs_familyEnergy_colour_sub_le f g
  have hp' := (abs_le.mp hp).2
  have hq' := (abs_le.mp hq).1
  linarith

/-- An increment obtained with the old source survives a subsequent actual
recolouring up to its explicit edit charge. -/
theorem familyEnergy_increment_after_colour_edit (P Q : FacePartition k I V)
    (f g : ∀ e : Face k I, LocalVertices V e.val → J) {η : ℝ}
    (hinc : P.familyEnergy (fun j e => labelCell (f e) j) + η ≤
      Q.familyEnergy (fun j e => labelCell (f e) j)) :
    P.familyEnergy (fun j e => labelCell (f e) j) + η ≤
      Q.familyEnergy (fun j e => labelCell (g e) j) + 4 * colourEditMass f g := by
  have h := (abs_le.mp (Q.abs_familyEnergy_colour_sub_le f g)).2
  linarith

end SingletonTransfer.Regularity.FacePartition
