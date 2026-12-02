module

public import SingletonTransfer.Regularity.ComplexProfileRestriction

/-!
# Reading an entire local subprofile from a larger actual profile

A repaired source may decode from both its lower boundary and its own
top label. Reading the complete subprofile retains both pieces on the
same actual subface, with no independent or inconsistent label choices.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open PartiteComplex LocalVertices

universe u v

attribute [local instance] Classical.propDecidable

variable {I : Type u} [Fintype I] {V : I → Type v} {a : ℕ → ℕ} {s : ℕ}

/-- An ambient selected face contained in X, as a selected face on X. -/
def selectedFaceWithin (X : Finset I) (Y : ↥(completeFaces (I := I) s))
    (hY : Y.val ⊆ X) : ↥(completeFaces (I := X) s) :=
  ⟨Y.val.subtype (fun i => i ∈ X), by
    have hc := congrArg Finset.card (Finset.subtype_map_of_mem hY)
    have hcard : (Y.val.subtype (fun i => i ∈ X)).card = Y.val.card := by
      simpa only [Finset.card_map] using hc
    rw [mem_completeFaces, hcard]
    exact (mem_completeFaces s Y.val).mp Y.property⟩

/-- The selected face retains its exact ambient identity. -/
theorem liftFace_selectedFaceWithin (X : Finset I)
    (Y : ↥(completeFaces (I := I) s)) (hY : Y.val ⊆ X) :
    liftFace X (selectedFaceWithin X Y hY) = Y := by
  apply Subtype.ext
  exact Finset.subtype_map_of_mem hY

theorem card_selectedFaceWithin (X : Finset I)
    (Y : ↥(completeFaces (I := I) s)) (hY : Y.val ⊆ X) :
    (selectedFaceWithin X Y hY).val.card = Y.val.card := by
  rw [← card_liftFace X, liftFace_selectedFaceWithin]

/-- Read every actual lower and top label on a contained index subset. -/
def readLocalProfile (X : Finset I) (p : Profile X s a)
    (D : Finset I) (hD : D ⊆ X) : Profile D s a := fun Y =>
  Fin.cast (congrArg a ((card_selectedFaceWithin X (liftFace D Y)
    ((liftFace_subset D Y).trans hD)).trans (card_liftFace D Y)))
    (p (selectedFaceWithin X (liftFace D Y) ((liftFace_subset D Y).trans hD)))

/-- Reading an actual profile gives exactly the profile of the same
restricted assignment on the actual contained set of indices. -/
theorem readLocalProfile_ofAssignment (Q : Labeling V s a) (X : Finset I)
    (x : LocalVertices V X) (D : Finset I) (hD : D ⊆ X) :
    readLocalProfile X (ofAssignment (Q.restrict X) x) D hD =
      ofAssignment (Q.restrict D) (LocalVertices.restrict hD x) := by
  funext Y
  apply Fin.ext
  change (Q.label (liftFace X (selectedFaceWithin X (liftFace D Y)
    ((liftFace_subset D Y).trans hD)))
    (liftLocal X _ (LocalVertices.globalRestrict x _))).val =
    (Q.label (liftFace D Y)
      (liftLocal D Y (LocalVertices.globalRestrict (LocalVertices.restrict hD x) Y.val))).val
  rw [liftLocal_globalRestrict, liftLocal_globalRestrict, LocalVertices.restrict_restrict]
  have hgeneral (Z : ↥(completeFaces (I := I) s)) (hZ : Z.val ⊆ X)
      (heq : Z = liftFace D Y) :
      (Q.label Z (LocalVertices.restrict hZ x)).val =
        (Q.label (liftFace D Y)
          (LocalVertices.restrict ((liftFace_subset D Y).trans hD) x)).val := by
    subst Z
    rfl
  exact hgeneral _ _ (liftFace_selectedFaceWithin X (liftFace D Y) _)

end SingletonTransfer.Regularity.ComplexPartition
