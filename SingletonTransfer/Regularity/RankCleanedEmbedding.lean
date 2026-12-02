module

public import SingletonTransfer.Regularity.RankCleanedRelations
public import SingletonTransfer.Regularity.ReducedComplexEmbedding
public import SingletonTransfer.Regularity.AssignmentCylinderCounts

/-!
# A surviving crossing copy gives an actual reduced embedding

Every copy whose vertices occupy distinct retained classes extends to
one genuine global vertex assignment. Its actual lower labels therefore
form one coherent common profile, while its surviving edges select the
corresponding regular dense tuples. No abstract compatibility assumption
is introduced when passing from the cleaned host to the reduced graph.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

open PartiteComplex LocalVertices FacePartition ComplexPartition

universe u v w

attribute [local instance] Classical.propDecidable

variable {I : Type u} [Fintype I] {V : I → Type v}
  [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]

omit [∀ i, Fintype (V i)] in
/-- Every actual crossing vertex set extends to one full vertex assignment. -/
theorem exists_global_assignment_of_crossing (E : Finset (Sigma V)) (hE : Crossing E) :
    ∃ x : ∀ i, V i, ∀ v ∈ E, (⟨v.fst, x v.fst⟩ : Sigma V) = v := by
  let S := clusterSupport E
  let z : CrossingSets (V := V) S := ⟨E, hE, rfl⟩
  let x := joinGlobal S z.assignment (Classical.arbitrary _)
  have hx : globalRestrict x S = z.assignment := globalRestrict_joinGlobal_left _ _ _
  refine ⟨x, ?_⟩
  intro v hv
  have hi : v.fst ∈ S := Finset.mem_image.mpr ⟨v, hv, rfl⟩
  have hxv : x v.fst = z.assignment ⟨v.fst, hi⟩ := congrFun hx ⟨v.fst, hi⟩
  have hm : (⟨v.fst, x v.fst⟩ : Sigma V) ∈ E := by
    rw [hxv]
    exact z.assignment_mem ⟨v.fst, hi⟩
  exact hE hm hv rfl

namespace ComplexPartition

variable [LinearOrder I] {J : Type w} [Fintype J] [DecidableEq J]
  {r : ℕ} {a : ℕ → ℕ}

omit [DecidableEq J] in
/-- A surviving copy on distinct actual retained classes determines a
reduced embedding over one actual common lower profile. -/
theorem Labeling.exists_reduced_embedding_of_cleanedHost_embedding
    (P : Labeling V (r + 1) a) (hatop : 0 < a (r + 1))
    (hsurj : ∀ e : Face (r + 1) I, Function.Surjective (P.topLabel e))
    (G : KGraph (r + 2) (Sigma V)) (q : ℕ) (ε τ : ℝ)
    (F : KGraph (r + 2) J)
    (f : KGraph.Embedding F (partiteGraph (P.cleanedHostRelations G q ε τ)))
    (hinj : Function.Injective fun j => (f j).fst) :
    ∃ p : Profile I r a, ∃ e : ReducedGraph.Embedding F
      ((P.topFacePartition hatop hsurj).regularReduced
        (fun X => relation (P.truncate (Nat.le_succ r)) p X.val)
        (fun X => relation (P.truncate (Nat.le_succ r)) p X.val ∩ hostRelation G X.val)
        (fun X _ => FaceTest q X) ε τ),
      ∀ j, e.vertexMap j = (f j).fst := by
  let E := Finset.univ.image f
  have hE : Crossing E := by
    intro x hx y hy hxy
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hy
    exact congrArg f (hinj hxy)
  obtain ⟨x, hx⟩ := exists_global_assignment_of_crossing E hE
  have hxf (j : J) : (⟨(f j).fst, x (f j).fst⟩ : Sigma V) = f j :=
    hx (f j) (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
  let φ : J ↪ I := ⟨fun j => (f j).fst, hinj⟩
  let pfull := ofAssignment P x
  let p := truncateProfile pfull (Nat.le_succ r)
  let A := (P.topFacePartition hatop hsurj).regularReduced
    (fun X => relation (P.truncate (Nat.le_succ r)) p X.val)
    (fun X => relation (P.truncate (Nat.le_succ r)) p X.val ∩ hostRelation G X.val)
    (fun X _ => FaceTest q X) ε τ
  have hfun : f.toFun = typedAssignment φ (fun j => x (φ j)) := by
    funext j
    exact (hxf j).symm
  have hedge (X : Finset J) (hX : X ∈ F.edges) :
      A.sectionTuple (topProfileLabel pfull) (Face.map φ ⟨X, F.uniform X hX⟩) ∈
        A.tuples (Face.map φ ⟨X, F.uniform X hX⟩) := by
    have hcard : (X.image φ).card = r + 2 := by
      rw [Finset.card_image_of_injective _ φ.injective, F.uniform X hX]
    let Y : Face (r + 2) I := ⟨X.image φ, hcard⟩
    have hmap : Face.map φ ⟨X, F.uniform X hX⟩ = Y := by
      apply Subtype.ext
      exact Finset.map_eq_image _ _
    have himage : X.image f = toEdge (globalRestrict x Y.val) := by
      rw [hfun, image_typedAssignment]
      exact typedLocalEdge_pull φ X (globalRestrict x Y.val)
    have hlocal : globalRestrict x Y.val ∈ P.cleanedHostRelations G q ε τ Y := by
      apply (toEdge_mem_partiteGraph _ Y _).mp
      rw [← himage]
      exact f.map_edge X hX
    rw [hmap]
    exact P.cleanedHostRelations_selected hatop hsurj G q ε τ x Y hlocal
  refine ⟨p, ⟨φ, topProfileLabel pfull, hedge⟩, ?_⟩
  intro j
  rfl

end ComplexPartition
end SingletonTransfer.Regularity
