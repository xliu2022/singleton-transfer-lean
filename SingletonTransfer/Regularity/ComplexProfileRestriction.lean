module

public import SingletonTransfer.Regularity.ComplexProfiles

/-!
# Restricting complete profiles to actual index subsets

The faces on an index subset embed into the ambient faces, preserving
their ranks. Restricting actual labels and independent profiles commutes
with taking the profile of a vertex assignment. The local profile fiber
is precisely the original coherent relation on that index subset.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open PartiteComplex

universe u v

attribute [local instance] Classical.propDecidable

variable {I : Type u} [Fintype I] {V : I → Type v}
  {s : ℕ} {a : ℕ → ℕ}

/-- Inclusion of all selected faces on `X` into the ambient selected faces. -/
def liftFace (X : Finset I) :
    ↥(completeFaces (I := X) s) ↪ ↥(completeFaces (I := I) s) where
  toFun Y := ⟨Y.val.map (Function.Embedding.subtype (fun i => i ∈ X)), by
    rw [mem_completeFaces, Finset.card_map]
    exact (mem_completeFaces s Y.val).mp Y.property⟩
  inj' := by
    intro Y Z h
    apply Subtype.ext
    exact Finset.map_injective _ (congrArg Subtype.val h)

@[simp] theorem liftFace_val (X : Finset I)
    (Y : ↥(completeFaces (I := X) s)) :
    (liftFace X Y).val = Y.val.map (Function.Embedding.subtype (fun i => i ∈ X)) := rfl

@[simp] theorem card_liftFace (X : Finset I)
    (Y : ↥(completeFaces (I := X) s)) :
    (liftFace X Y).val.card = Y.val.card := Finset.card_map _

theorem liftFace_subset (X : Finset I)
    (Y : ↥(completeFaces (I := X) s)) : (liftFace X Y).val ⊆ X := by
  intro i hi
  obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
  exact j.property

/-- Exactly the ambient faces lying inside `X` occur in this inclusion. -/
theorem exists_liftFace_iff (X : Finset I)
    (Y : ↥(completeFaces (I := I) s)) :
    (∃ Z : ↥(completeFaces (I := X) s), liftFace X Z = Y) ↔ Y.val ⊆ X := by
  constructor
  · rintro ⟨Z, rfl⟩
    exact liftFace_subset X Z
  · intro hYX
    let Z : Finset X := Y.val.subtype (fun i => i ∈ X)
    have hmap : Z.map (Function.Embedding.subtype (fun i => i ∈ X)) = Y.val :=
      Finset.subtype_map_of_mem hYX
    have hcard : Z.card = Y.val.card := by rw [← hmap, Finset.card_map]
    have hZ : Z ∈ completeFaces (I := X) s := by
      rw [mem_completeFaces, hcard]
      exact (mem_completeFaces s Y.val).mp Y.property
    exact ⟨⟨Z, hZ⟩, Subtype.ext hmap⟩

/-- Relabel the same selected vertices using the ambient face indices. -/
def liftLocal (X : Finset I) (Y : ↥(completeFaces (I := X) s))
    (x : LocalVertices (fun i : X => V i.val) Y.val) :
    LocalVertices V (liftFace X Y).val :=
  fun i => x ⟨⟨i.val, liftFace_subset X Y i.property⟩, by
    obtain ⟨j, hj, hji⟩ := Finset.mem_map.mp i.property
    have heq : (⟨i.val, liftFace_subset X Y i.property⟩ : X) = j :=
      Subtype.ext hji.symm
    rw [heq]
    exact hj⟩

@[simp] theorem liftLocal_globalRestrict (X : Finset I)
    (Y : ↥(completeFaces (I := X) s)) (x : LocalVertices V X) :
    liftLocal X Y (LocalVertices.globalRestrict x Y.val) =
      LocalVertices.restrict (liftFace_subset X Y) x := rfl

/-- Restrict the actual label functions to a selected set of clusters. -/
def Labeling.restrict (P : Labeling V s a) (X : Finset I) :
    Labeling (fun i : X => V i.val) s a where
  label Y x := Fin.cast (congrArg a (card_liftFace X Y))
    (P.label (liftFace X Y) (liftLocal X Y x))

/-- Restrict an independent complete profile to the faces inside `X`. -/
def restrictProfile (p : Profile I s a) (X : Finset I) : Profile X s a :=
  fun Y => Fin.cast (congrArg a (card_liftFace X Y)) (p (liftFace X Y))

@[simp] theorem restrictProfile_apply (p : Profile I s a) (X : Finset I)
    (Y : ↥(completeFaces (I := X) s)) :
    restrictProfile p X Y =
      Fin.cast (congrArg a (card_liftFace X Y)) (p (liftFace X Y)) := rfl

/-- Actual profiles commute with restriction to a set of clusters. -/
theorem ofAssignment_restrict (P : Labeling V s a) (X : Finset I)
    (x : ∀ i, V i) :
    ofAssignment (P.restrict X) (LocalVertices.globalRestrict x X) =
      restrictProfile (ofAssignment P x) X := by
  funext Y
  change Fin.cast (congrArg a (card_liftFace X Y)) (P.label _ (liftLocal X Y
    (LocalVertices.globalRestrict (LocalVertices.globalRestrict x X) Y.val))) = _
  rw [liftLocal_globalRestrict, LocalVertices.restrict_globalRestrict]
  rfl

variable [∀ i, Fintype (V i)]

/-- A local profile fiber is the coherent ambient relation on that index set. -/
theorem fiber_restrict_eq_relation (P : Labeling V s a) (p : Profile I s a)
    (X : Finset I) :
    fiber (P.restrict X) (restrictProfile p X) = relation P p X := by
  ext x
  rw [mem_fiber, mem_relation]
  constructor
  · intro hx Y hYX
    obtain ⟨Z, rfl⟩ := (exists_liftFace_iff X Y).mpr hYX
    have h := congrFun hx Z
    change Fin.cast (congrArg a (card_liftFace X Z)) (P.label (liftFace X Z)
      (liftLocal X Z (LocalVertices.globalRestrict x Z.val))) =
      Fin.cast (congrArg a (card_liftFace X Z)) (p (liftFace X Z)) at h
    rw [liftLocal_globalRestrict] at h
    exact Fin.cast_injective _ h
  · intro hx
    funext Y
    change Fin.cast (congrArg a (card_liftFace X Y)) (P.label (liftFace X Y)
      (liftLocal X Y (LocalVertices.globalRestrict x Y.val))) =
      Fin.cast (congrArg a (card_liftFace X Y)) (p (liftFace X Y))
    rw [liftLocal_globalRestrict, hx (liftFace X Y) (liftFace_subset X Y)]

end SingletonTransfer.Regularity.ComplexPartition
