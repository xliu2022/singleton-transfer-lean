module

public import SingletonTransfer.Regularity.FaceEnergyTransfer
public import SingletonTransfer.Regularity.FamilyFaceEnergy

/-!
# Simultaneous density transfer for a finite family

The energy gap pays for density changes on all colours and constituents at
once. Summing the actual normalized exceptional counts introduces no further
factor for the number of colours or constituents.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.FacePartition

open scoped BigOperators

universe u v w

attribute [local instance] Classical.propDecidable

variable {k : ℕ} {I : Type u} [Fintype I] [LinearOrder I]
  {V : I → Type v} [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
  {J : Type w} [Fintype J]

/-- Different positive tolerances can be charged to their exact squared
weights in the common family energy budget. The nondivided form allows zero. -/
theorem Refines.sum_family_densityChange_weighted_le {P Q : FacePartition k I V}
    (hQP : Q.Refines P)
    (E : J → ∀ e : Face k I, Finset (LocalVertices V e.val))
    (η : J → Face k I → ℝ) (hη : ∀ j e, 0 ≤ η j e) :
    (∑ j, ∑ e : Face k I,
      ((densityChangeSet P Q e (E j e) (η j e)).card : ℝ) /
        Fintype.card (LocalVertices V e.val) * (η j e) ^ 2) ≤
      Q.familyEnergy E - P.familyEnergy E := by
  calc
    _ ≤ ∑ j, ∑ e : Face k I,
        (Q.profileEnergy e (E j e) - P.profileEnergy e (E j e)) := by
      apply Finset.sum_le_sum
      intro j _
      exact Finset.sum_le_sum (fun e _ =>
        hQP.densityChange_fraction_mul_sq_le e (E j e) (hη j e))
    _ = _ := by
      simp only [familyEnergy, totalEnergy, profileEnergy, Finset.sum_sub_distrib]

/-- One common tolerance controls the sum of all actual exceptional fractions. -/
theorem Refines.sum_family_densityChange_fraction_mul_sq_le
    {P Q : FacePartition k I V} (hQP : Q.Refines P)
    (E : J → ∀ e : Face k I, Finset (LocalVertices V e.val))
    {η : ℝ} (hη : 0 ≤ η) :
    (∑ j, ∑ e : Face k I, ((densityChangeSet P Q e (E j e) η).card : ℝ) /
      Fintype.card (LocalVertices V e.val)) * η ^ 2 ≤
      Q.familyEnergy E - P.familyEnergy E := by
  simpa only [Finset.sum_mul] using
    hQP.sum_family_densityChange_weighted_le E (fun _ _ => η) (fun _ _ => hη)

/-- A small family-energy gap retains the densities on all colours and
constituents outside a total actual exceptional fraction at most `ε`. -/
theorem Refines.sum_family_densityChange_fraction_le_of_gap
    {P Q : FacePartition k I V} (hQP : Q.Refines P)
    (E : J → ∀ e : Face k I, Finset (LocalVertices V e.val))
    {η ε : ℝ} (hη : 0 < η)
    (hgap : Q.familyEnergy E - P.familyEnergy E ≤ ε * η ^ 2) :
    (∑ j, ∑ e : Face k I, ((densityChangeSet P Q e (E j e) η).card : ℝ) /
      Fintype.card (LocalVertices V e.val)) ≤ ε := by
  have h := (hQP.sum_family_densityChange_fraction_mul_sq_le E hη.le).trans hgap
  exact (mul_le_mul_iff_left₀ (sq_pos_of_pos hη)).mp (by simpa only [mul_comm] using h)

/-- A single constituent of a single colour is controlled by the same
family-energy gap, since all other increments are nonnegative. -/
theorem Refines.profileEnergy_gap_le_family {P Q : FacePartition k I V}
    (hQP : Q.Refines P)
    (E : J → ∀ e : Face k I, Finset (LocalVertices V e.val))
    (j : J) (e : Face k I) :
    Q.profileEnergy e (E j e) - P.profileEnergy e (E j e) ≤
      Q.familyEnergy E - P.familyEnergy E := by
  have h := hQP.familyEnergy_increment_of_profile E j e
    (a := Q.profileEnergy e (E j e) - P.profileEnergy e (E j e)) (by linarith)
  linarith

end SingletonTransfer.Regularity.FacePartition
