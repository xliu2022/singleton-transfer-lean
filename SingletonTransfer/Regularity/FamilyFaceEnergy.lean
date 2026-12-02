module

public import SingletonTransfer.Regularity.SimultaneousFaceRegularity

/-!
# Profile energy for a finite family of actual edge sets

One common face partition is used for every colour and every constituent.
Its total energy is the sum of the existing constituent energies. A witness
for any one member increases this sum, while all other members are monotone.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.FacePartition

open scoped BigOperators
open WeightedKernel Reduced.Sampling

universe u v w

attribute [local instance] Classical.propDecidable

variable {k : ℕ} {I : Type u} [Fintype I] [LinearOrder I]
  {V : I → Type v} [∀ i, Fintype (V i)]
  {J : Type w} [Fintype J]

/-- The actual profile energy summed over colours and constituents. -/
def familyEnergy (P : FacePartition k I V)
    (E : J → ∀ e : Face k I, Finset (LocalVertices V e.val)) : ℝ :=
  ∑ j, P.totalEnergy (E j)

variable [∀ i, Nonempty (V i)]

theorem familyEnergy_nonneg (P : FacePartition k I V)
    (E : J → ∀ e : Face k I, Finset (LocalVertices V e.val)) :
    0 ≤ P.familyEnergy E :=
  Finset.sum_nonneg (fun j _ => P.totalEnergy_nonneg (E j))

/-- Every colour and constituent contributes at most one. -/
theorem familyEnergy_le_card (P : FacePartition k I V)
    (E : J → ∀ e : Face k I, Finset (LocalVertices V e.val)) :
    P.familyEnergy E ≤ (Fintype.card J : ℝ) * Fintype.card (Face k I) := by
  calc
    _ ≤ ∑ _j : J, (Fintype.card (Face k I) : ℝ) :=
      Finset.sum_le_sum (fun j _ => P.totalEnergy_le_card (E j))
    _ = _ := by simp

theorem Refines.familyEnergy_mono {P Q : FacePartition k I V}
    (hQP : Q.Refines P)
    (E : J → ∀ e : Face k I, Finset (LocalVertices V e.val)) :
    P.familyEnergy E ≤ Q.familyEnergy E :=
  Finset.sum_le_sum (fun j _ => hQP.totalEnergy_mono (E j))

/-- A gain for one colour is a gain for the common family energy. -/
theorem Refines.familyEnergy_increment {P Q : FacePartition k I V}
    (hQP : Q.Refines P)
    (E : J → ∀ e : Face k I, Finset (LocalVertices V e.val)) (j : J)
    {a : ℝ} (hinc : P.totalEnergy (E j) + a ≤ Q.totalEnergy (E j)) :
    P.familyEnergy E + a ≤ Q.familyEnergy E := by
  let D (i : J) := Q.totalEnergy (E i) - P.totalEnergy (E i)
  have hD (i : J) : 0 ≤ D i := sub_nonneg.mpr (hQP.totalEnergy_mono (E i))
  have hsingle : D j ≤ ∑ i : J, D i :=
    Finset.single_le_sum (fun i _ => hD i) (Finset.mem_univ j)
  have hsum : (∑ i : J, D i) = Q.familyEnergy E - P.familyEnergy E := by
    simp only [D, familyEnergy, Finset.sum_sub_distrib]
  rw [hsum] at hsingle
  dsimp only [D] at hsingle
  linarith

/-- The actual witness step at one colour and constituent is sufficient. -/
theorem Refines.familyEnergy_increment_of_profile {P Q : FacePartition k I V}
    (hQP : Q.Refines P)
    (E : J → ∀ e : Face k I, Finset (LocalVertices V e.val))
    (j : J) (e : Face k I) {a : ℝ}
    (hinc : P.profileEnergy e (E j e) + a ≤ Q.profileEnergy e (E j e)) :
    P.familyEnergy E + a ≤ Q.familyEnergy E :=
  hQP.familyEnergy_increment E j (hQP.totalEnergy_increment (E j) e hinc)

omit [∀ i, Nonempty (V i)] in
@[simp] theorem familyEnergy_empty (P : FacePartition k I V)
    [IsEmpty J] (E : J → ∀ e : Face k I, Finset (LocalVertices V e.val)) :
    P.familyEnergy E = 0 := by
  simp [familyEnergy]

end SingletonTransfer.Regularity.FacePartition
