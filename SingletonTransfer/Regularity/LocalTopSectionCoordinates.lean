module

public import SingletonTransfer.Regularity.TopFacePartition

/-!
# Exact reduced tuple and local top-section coordinates

Deleting one vertex of a source-rank face enumerates every local top face
exactly once. Thus reduced tuples and independent local top sections are
equivalent actual finite types. Profile restriction commutes with adding
the top labels, and each reduced tuple cell is precisely the corresponding
local full-profile fibre above its fixed lower profile.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open PartiteComplex LocalVertices FacePartition

universe u v

attribute [local instance] Classical.propDecidable

variable {I : Type u} [Fintype I] {r : ℕ} {a : ℕ → ℕ}

omit [Fintype I] in
/-- A contained local face maps back to the identical ambient face. -/
theorem map_faceWithin {d : ℕ} (X : Finset I) (e : Face d I) (he : e.val ⊆ X) :
    Face.map (Function.Embedding.subtype (fun i => i ∈ X)) (faceWithin X e he) = e := by
  apply Subtype.ext
  exact Finset.subtype_map_of_mem he

omit [Fintype I] in
/-- Every local face lies in the actual index set after its inclusion. -/
theorem map_subtype_face_subset {d : ℕ} (X : Finset I) (e : Face d X) :
    (Face.map (Function.Embedding.subtype (fun i => i ∈ X)) e).val ⊆ X := by
  intro i hi
  obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
  exact j.property

/-- Restrict an independent top section to actual local faces. -/
def restrictTopSection (χ : Face (r + 1) I → Fin (a (r + 1))) (X : Finset I) :
    Face (r + 1) X → Fin (a (r + 1)) :=
  fun e => χ (Face.map (Function.Embedding.subtype (fun i => i ∈ X)) e)

/-- Restriction preserves exactly the chosen lower and top coordinates. -/
theorem restrictProfile_extendProfile (p : Profile I r a)
    (χ : Face (r + 1) I → Fin (a (r + 1))) (X : Finset I) :
    restrictProfile (extendProfile p χ) X =
      extendProfile (restrictProfile p X) (restrictTopSection χ X) := by
  funext Y
  apply Fin.ext
  change (extendProfile p χ (liftFace X Y)).val = _
  by_cases hY : Y.val.card ≤ r
  · have hLift : (liftFace X Y).val.card ≤ r := by rwa [card_liftFace]
    simp only [extendProfile, hLift, hY, ↓reduceDIte]
    rfl
  · have hLift : ¬ (liftFace X Y).val.card ≤ r := by rwa [card_liftFace]
    simp only [extendProfile, hLift, hY, ↓reduceDIte, Fin.val_cast]
    rfl

variable [LinearOrder I]

/-- Vertex-deletion coordinates are exactly the local codimension-one faces. -/
def localTopFaceEquiv (e : Face (r + 2) I) : Fin (r + 2) ≃ Face (r + 1) e.val :=
  Equiv.ofBijective
    (fun i => faceWithin e.val (KGraph.faceTuple e.val e.property i)
      (KGraph.faceTuple_subset e.val e.property i)) (by
      constructor
      · intro i j hij
        apply KGraph.faceTuple_injective e.val e.property
        have h := congrArg (Face.map (Function.Embedding.subtype (fun x => x ∈ e.val))) hij
        simpa only [map_faceWithin] using h
      · intro Y
        obtain ⟨i, hi⟩ := KGraph.faceTuple_surjective e.val e.property (by omega)
          (Face.map (Function.Embedding.subtype (fun x => x ∈ e.val)) Y)
          (map_subtype_face_subset e.val Y)
        refine ⟨i, ?_⟩
        apply (Face.map (Function.Embedding.subtype (fun x => x ∈ e.val))).injective
        rw [map_faceWithin]
        exact hi)

omit [Fintype I] in
@[simp] theorem localTopFaceEquiv_apply (e : Face (r + 2) I) (i : Fin (r + 2)) :
    localTopFaceEquiv e i = faceWithin e.val (KGraph.faceTuple e.val e.property i)
      (KGraph.faceTuple_subset e.val e.property i) := rfl

omit [Fintype I] in
/-- The local enumeration maps to the actual ordered deletion tuple. -/
@[simp] theorem map_localTopFaceEquiv (e : Face (r + 2) I) (i : Fin (r + 2)) :
    Face.map (Function.Embedding.subtype (fun x => x ∈ e.val)) (localTopFaceEquiv e i) =
      KGraph.faceTuple e.val e.property i :=
  map_faceWithin e.val (KGraph.faceTuple e.val e.property i)
    (KGraph.faceTuple_subset e.val e.property i)

omit [Fintype I] in
/-- Reading the inverse coordinate gives the same ambient face. -/
theorem faceTuple_localTopFaceEquiv_symm (e : Face (r + 2) I)
    (Y : Face (r + 1) e.val) :
    KGraph.faceTuple e.val e.property ((localTopFaceEquiv e).symm Y) =
      Face.map (Function.Embedding.subtype (fun x => x ∈ e.val)) Y := by
  rw [← map_localTopFaceEquiv, Equiv.apply_symm_apply]

/-- The actual tuple labels and local top-section labels are equivalent. -/
def localTopSectionEquiv (e : Face (r + 2) I) (M : ℕ) :
    (Fin (r + 2) → Fin M) ≃ (Face (r + 1) e.val → Fin M) where
  toFun z Y := z ((localTopFaceEquiv e).symm Y)
  invFun χ i := χ (localTopFaceEquiv e i)
  left_inv z := by funext i; simp only [Equiv.symm_apply_apply]
  right_inv χ := by funext Y; simp only [Equiv.apply_symm_apply]

omit [Fintype I] in
@[simp] theorem localTopSectionEquiv_apply_face (e : Face (r + 2) I) (M : ℕ)
    (z : Fin (r + 2) → Fin M) (i : Fin (r + 2)) :
    localTopSectionEquiv e M z (localTopFaceEquiv e i) = z i := by
  change z ((localTopFaceEquiv e).symm (localTopFaceEquiv e i)) = z i
  rw [Equiv.symm_apply_apply]

omit [Fintype I] in
@[simp] theorem localTopSectionEquiv_symm_apply (e : Face (r + 2) I) (M : ℕ)
    (χ : Face (r + 1) e.val → Fin M) (i : Fin (r + 2)) :
    (localTopSectionEquiv e M).symm χ i = χ (localTopFaceEquiv e i) := rfl

omit [Fintype I] in
/-- A global section's tuple has exactly its restricted local coordinates. -/
theorem localTopSectionEquiv_globalSection (e : Face (r + 2) I)
    (χ : Face (r + 1) I → Fin (a (r + 1))) :
    localTopSectionEquiv e (a (r + 1))
      (fun i => χ (KGraph.faceTuple e.val e.property i)) = restrictTopSection χ e.val := by
  funext Y
  change χ (KGraph.faceTuple e.val e.property ((localTopFaceEquiv e).symm Y)) =
    χ (Face.map (Function.Embedding.subtype (fun x => x ∈ e.val)) Y)
  rw [faceTuple_localTopFaceEquiv_symm]

variable {V : I → Type v} [∀ i, Fintype (V i)]

/-- Every reduced tuple cell is exactly its local complete profile fibre
above the fixed restricted lower profile, with no counting multiplicity. -/
theorem topFacePartition_cellEdges_eq_local_fiber
    (P : Labeling V (r + 1) a) (hatop : 0 < a (r + 1))
    (hsurj : ∀ e : Face (r + 1) I, Function.Surjective (P.topLabel e))
    (p : Profile I r a) (e : Face (r + 2) I)
    (z : (P.topFacePartition hatop hsurj).Profile e) :
    (P.topFacePartition hatop hsurj).cellEdges e
      (relation (P.truncate (Nat.le_succ r)) p e.val) z =
      fiber (P.restrict e.val)
        (extendProfile (restrictProfile p e.val)
          (localTopSectionEquiv e (a (r + 1)) z)) := by
  obtain ⟨χ, hχ⟩ := exists_topSection_of_tuple P hatop hsurj e z
  have hz : z = fun i => χ (KGraph.faceTuple e.val e.property i) :=
    funext (fun i => (hχ i).symm)
  rw [hz, topFacePartition_cellEdges_section, ← fiber_restrict_eq_relation,
    restrictProfile_extendProfile, localTopSectionEquiv_globalSection]

end SingletonTransfer.Regularity.ComplexPartition
