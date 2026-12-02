module

public import SingletonTransfer.Regularity.LocalPairProfileRead
public import SingletonTransfer.Regularity.ParentFaceAssignments
public import SingletonTransfer.Regularity.TypeMapTests

/-!
# Reading actual top-face labels from a local hierarchy profile

Every ambient top-face contained in an index set is a genuine local top-face on
that set. Reading its label from the restricted positive-rank profile recovers
the same actual top label on the restricted vertex assignment.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open PartiteComplex LocalVertices

universe u v

attribute [local instance] Classical.propDecidable

variable {I : Type u} [Fintype I] {V : I → Type v} {a : ℕ → ℕ} {r : ℕ}

/-- Lifting this local top-face returns the same ambient selected top-face. -/
theorem liftFace_topFace_faceWithin_general (X : Finset I) (e : Face (r + 1) I) (he : e.val ⊆ X) :
    liftFace X (topFace (faceWithin X e he)) = topFace e := by
  apply Subtype.ext
  exact Finset.subtype_map_of_mem he

/-- The top-face component of an arbitrary actual local positive-rank profile. -/
def readLocalTop (X : Finset I) (p : Profile X (r + 1) a)
    (e : Face (r + 1) I) (he : e.val ⊆ X) : Fin (a (r + 1)) :=
  topProfileLabel p (faceWithin X e he)

/-- On an actual profile, local top-face reading is the old top-label
function applied to exactly the restricted coordinates. -/
theorem readLocalTop_ofAssignment (Q : Labeling V (r + 1) a) (X : Finset I)
    (x : LocalVertices V X) (e : Face (r + 1) I) (he : e.val ⊆ X) :
    readLocalTop X (ofAssignment (Q.restrict X) x) e he =
      Q.topLabel e (LocalVertices.restrict he x) := by
  apply Fin.ext
  change (Q.label (liftFace X (topFace (faceWithin X e he)))
    (liftLocal X (topFace (faceWithin X e he))
      (LocalVertices.globalRestrict x (topFace (faceWithin X e he)).val))).val = _
  rw [liftLocal_globalRestrict]
  have hface := liftFace_topFace_faceWithin_general X e he
  have hgeneral (Y : ↥(completeFaces (I := I) (r + 1))) (hY : Y.val ⊆ X)
      (hEq : Y = topFace e) :
      (Q.label Y (LocalVertices.restrict hY x)).val =
        (Q.topLabel e (LocalVertices.restrict he x)).val := by
    subst Y
    rfl
  exact hgeneral _ _ hface

end SingletonTransfer.Regularity.ComplexPartition
