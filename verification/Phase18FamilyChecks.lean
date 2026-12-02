module

public import SingletonTransfer.Regularity.FamilyFaceRegularityCounts
public import SingletonTransfer.Regularity.TrivialPartition

/-!
Kernel checks for common family regularity. They include an empty family,
an empty constituent space, overlapping colours, and a two-colour actual
edge/nonedge family with a nonmonotone output test schedule.
-/

@[expose] public section

noncomputable section

open SingletonTransfer SingletonTransfer.Regularity
open SingletonTransfer.Regularity.FacePartition
open SingletonTransfer.WeightedKernel SingletonTransfer.Reduced.Sampling
open scoped BigOperators

namespace Phase18FamilyChecks

attribute [local instance] Classical.propDecidable

-- 1. An empty colour family contributes no energy, with arbitrary clusters.
example (V : Fin 3 → Type) [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
    (P : FacePartition 3 (Fin 3) V)
    (E : Fin 0 → ∀ e : Face 3 (Fin 3), Finset (LocalVertices V e.val)) :
    P.familyEnergy E = 0 := P.familyEnergy_empty E

-- 2. A family has zero energy when there are no constituents, even if
-- its colour type is nonempty.
example (V : Fin 2 → Type) [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
    (P : FacePartition 3 (Fin 2) V)
    (E : Fin 5 → ∀ e : Face 3 (Fin 2), Finset (LocalVertices V e.val)) :
    P.familyEnergy E = 0 := by
  have hcard : Fintype.card (Face 3 (Fin 2)) = 0 := by
    simp
  have : IsEmpty (Face 3 (Fin 2)) := Fintype.card_eq_zero_iff.mp hcard
  simp [familyEnergy, totalEnergy]

-- 3. Overlapping colours really can use the full colour multiplicity.
-- Two copies of the complete host have energy two per constituent.
example {k : ℕ} {I : Type} [Fintype I] [LinearOrder I]
    {V : I → Type} [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
    (P : FacePartition k I V) :
    P.familyEnergy (fun _ : Bool => fun _ => Finset.univ) =
      2 * (Fintype.card (Face k I) : ℝ) := by
  have havg (e : Face k I) (x : LocalVertices V e.val) :
      conditionalAverage (uniformWeight (LocalVertices V e.val))
        (P.profile e) (indicator Finset.univ) x = 1 := by
    rw [conditionalAverage, cellAverage_uniform_indicator]
    have hcell : (labelCell (P.profile e) (P.profile e x)).Nonempty :=
      ⟨x, (mem_labelCell _ _ _).mpr rfl⟩
    simp only [relativeDensity, Finset.univ_inter]
    exact div_self (Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hcell))
  have henergy (e : Face k I) :
      partitionEnergy (uniformWeight (LocalVertices V e.val))
        (P.profile e) (indicator Finset.univ) = 1 := by
    simp only [partitionEnergy, normSq, havg, one_pow, mul_one]
    exact isProbabilityWeight_uniformWeight.2
  simp only [familyEnergy, totalEnergy, henergy]
  simp

abbrev twoVertices (_ : Fin 2) := Fin 2
def evenSum (e : Face 2 (Fin 2)) : Finset (LocalVertices twoVertices e.val) :=
  Finset.univ.filter fun a => (∑ i, (a i).val) % 2 = 0
def edgeAndNonedge (b : Bool) (e : Face 2 (Fin 2)) :
    Finset (LocalVertices twoVertices e.val) :=
  if b then evenSum e else Finset.univ \ evenSum e

def requestedTests (a : Face 1 (Fin 2) → ℕ) : ℕ :=
  if ∑ X, a X = 2 then 3 else 1

-- 4. Both colours of an actual partition are regularized by the same
-- refinement, and every prescribed initial face label is retained.
example (P : FacePartition 2 (Fin 2) twoVertices) {t : ℕ}
    (ht : ∀ X, P.size X ≤ t) :
    ∃ Q : FacePartition 2 (Fin 2) twoVertices, Q.Refines P ∧
      (∀ X, Q.size X ≤ scheduledFaceRefinementBound 2 requestedTests t 513) ∧
      ∀ b e, Q.badMass e (edgeAndNonedge b e) (requestedTests Q.size) (1 / 4) < 1 / 4 := by
  apply P.exists_bounded_family_face_regularity edgeAndNonedge requestedTests
    (by norm_num) ht 513
  norm_num [Face.card]

-- 5. The uniform bound may be chosen before the finite colour type and
-- all cluster orders, with at most seven colours and an arbitrary initial
-- partition with at most four labels per face.
example : ∃ t : ℕ, 4 ≤ t ∧
    ∀ (V : Fin 4 → Type) [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
      (J : Type) [Fintype J], Fintype.card J ≤ 7 →
      ∀ (P : FacePartition 3 (Fin 4) V), (∀ X, P.size X ≤ 4) →
      ∀ (E : J → ∀ e : Face 3 (Fin 4), Finset (LocalVertices V e.val)),
      ∃ Q : FacePartition 3 (Fin 4) V, Q.Refines P ∧
        (∀ X, Q.size X ≤ t) ∧ ∀ j e,
          Q.badMass e (E j e) (2 ^ ∑ X, Q.size X) (1 / 10) < 1 / 10 :=
  exists_family_face_regularity_bound 3 4 7 4 (fun a => 2 ^ ∑ X, a X) (by norm_num)

end Phase18FamilyChecks
