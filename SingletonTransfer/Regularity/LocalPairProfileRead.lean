module

public import SingletonTransfer.Regularity.RankColourApproximation
public import SingletonTransfer.Regularity.ParentFaceAssignments
public import SingletonTransfer.Regularity.TypeMapTests

/-!
# Reading actual pair labels from a local hierarchy profile

Every ambient pair contained in an index set is a genuine local pair on
that set. Reading its label from the restricted rank-two profile recovers
the same actual top label on the restricted vertex assignment.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open PartiteComplex LocalVertices

universe u v

attribute [local instance] Classical.propDecidable

variable {I : Type u} [Fintype I] {V : I → Type v} {a : ℕ → ℕ}

/-- A contained ambient face, viewed in its actual local index set. -/
def faceWithin {r : ℕ} (X : Finset I) (e : Face r I) (he : e.val ⊆ X) : Face r X :=
  ⟨e.val.subtype (fun i => i ∈ X), by
    have hm := Finset.subtype_map_of_mem he
    have hc := congrArg Finset.card hm
    simpa only [Finset.card_map, e.property] using hc⟩

/-- Lifting this local pair returns the same ambient selected pair. -/
theorem liftFace_topFace_faceWithin (X : Finset I) (e : Face 2 I) (he : e.val ⊆ X) :
    liftFace X (topFace (faceWithin X e he)) = topFace e := by
  apply Subtype.ext
  exact Finset.subtype_map_of_mem he

/-- The pair component of an arbitrary actual local rank-two profile. -/
def readLocalPair (X : Finset I) (p : Profile X 2 a)
    (e : Face 2 I) (he : e.val ⊆ X) : Fin (a 2) :=
  topProfileLabel p (faceWithin X e he)

/-- On an actual profile, local pair reading is the old top-label
function applied to exactly the restricted coordinates. -/
theorem readLocalPair_ofAssignment (Q : Labeling V 2 a) (X : Finset I)
    (x : LocalVertices V X) (e : Face 2 I) (he : e.val ⊆ X) :
    readLocalPair X (ofAssignment (Q.restrict X) x) e he =
      Q.topLabel e (LocalVertices.restrict he x) := by
  apply Fin.ext
  change (Q.label (liftFace X (topFace (faceWithin X e he)))
    (liftLocal X (topFace (faceWithin X e he))
      (LocalVertices.globalRestrict x (topFace (faceWithin X e he)).val))).val = _
  rw [liftLocal_globalRestrict]
  have hface := liftFace_topFace_faceWithin X e he
  have hgeneral (Y : ↥(completeFaces (I := I) 2)) (hY : Y.val ⊆ X)
      (hEq : Y = topFace e) :
      (Q.label Y (LocalVertices.restrict hY x)).val =
        (Q.topLabel e (LocalVertices.restrict he x)).val := by
    subst Y
    rfl
  exact hgeneral _ _ hface

end SingletonTransfer.Regularity.ComplexPartition
