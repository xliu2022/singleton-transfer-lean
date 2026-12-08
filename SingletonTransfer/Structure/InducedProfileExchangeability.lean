module

public import SingletonTransfer.Structure.InducedProfileEdgeLaw
public import SingletonTransfer.Structure.FiniteProjectiveRelabel

/-!
# Exchangeability of the actual random graph associated to a limit profile

Every embedding of the natural-number vertex set preserves the entire graph
law. The proof first establishes the exact finite induced-law reindexing
identity and then uses uniqueness of the actual projective extension.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.InducedProfile

open MeasureTheory
attribute [local instance] Classical.propDecidable

variable {k : ℕ}

def supportReindex (f : ℕ ↪ ℕ) (J : Finset (EdgeIndex k)) :
    support J ↪ support (J.map (edgeMap f)) where
  toFun x := ⟨f x, by
    obtain ⟨e, he, hx⟩ := Finset.mem_biUnion.mp x.property
    refine Finset.mem_biUnion.mpr ⟨edgeMap f e, Finset.mem_map.mpr ⟨e, he, rfl⟩, ?_⟩
    exact Finset.mem_image.mpr ⟨x.val, hx, rfl⟩⟩
  inj' := by
    intro x y h
    apply Subtype.ext
    exact f.injective (congrArg (fun z : support (J.map (edgeMap f)) => z.val) h)

theorem edgeMap_supportReindex_liftEdge (f : ℕ ↪ ℕ) (J : Finset (EdgeIndex k))
    (e : J) :
    edgeMap (supportReindex f J)
        (liftEdge (support J) e.val (edge_subset_support J e)) =
      liftEdge (support (J.map (edgeMap f))) (edgeMap f e.val)
        (edge_subset_support _
          ⟨edgeMap f e.val, Finset.mem_map.mpr ⟨e.val, e.property, rfl⟩⟩) := by
  apply (edgeMap (Function.Embedding.subtype (· ∈ support (J.map (edgeMap f))))).injective
  rw [edgeMap_liftEdge]
  calc
    _ = edgeMap f (edgeMap (Function.Embedding.subtype (· ∈ support J))
        (liftEdge (support J) e.val (edge_subset_support J e))) := by
      apply Subtype.ext
      simp only [edgeMap_val, Finset.image_image]
      rfl
    _ = _ := by rw [edgeMap_liftEdge]

theorem readEdges_reindex (f : ℕ ↪ ℕ) (J : Finset (EdgeIndex k))
    (A : Finset (Edge k (support (J.map (edgeMap f))))) :
    finiteCoordinateReindex (edgeMap f) J (readEdges (J.map (edgeMap f)) A) =
      readEdges J (restrict (supportReindex f J) A) := by
  funext e
  change decide (liftEdge (support (J.map (edgeMap f))) (edgeMap f e.val)
      (edge_subset_support _
        ⟨edgeMap f e.val, Finset.mem_map.mpr ⟨e.val, e.property, rfl⟩⟩) ∈ A) =
    decide (liftEdge (support J) e.val (edge_subset_support J e) ∈
      restrict (supportReindex f J) A)
  simp only [mem_restrict, edgeMap_supportReindex_liftEdge]

/-- The exact induced law is unchanged by embedding its vertex labels. -/
theorem finiteEdgeLaw_reindex (p : HomProfile k) (hp : p ∈ limitProfiles k)
    (f : ℕ ↪ ℕ) (J : Finset (EdgeIndex k)) :
    (finiteEdgeLaw p hp (J.map (edgeMap f))).map
        (finiteCoordinateReindex (edgeMap f) J) = finiteEdgeLaw p hp J := by
  unfold finiteEdgeLaw
  rw [law_map p hp (readEdges (J.map (edgeMap f)))
    (finiteCoordinateReindex (edgeMap f) J)
    (measurable_finiteCoordinateReindex (edgeMap f) J)]
  have he : finiteCoordinateReindex (edgeMap f) J ∘ readEdges (J.map (edgeMap f)) =
      fun A => readEdges J (restrict (supportReindex f J) A) := by
    funext A
    exact readEdges_reindex f J A
  rw [he, law_restrict]

/-- Vertex-embedding invariance of the actual infinite graph probability law.
In particular every permutation of its vertices preserves the law. -/
theorem infiniteGraphLaw_reindex (p : HomProfile k) (hp : p ∈ limitProfiles k)
    (f : ℕ ↪ ℕ) :
    (infiniteGraphLaw p hp).map (fun x e => x (edgeMap f e)) = infiniteGraphLaw p hp := by
  exact finiteProjectiveLimit_map_reindex
    (finiteEdgeLaw_projective p hp) (finiteEdgeLaw_projective p hp)
    (edgeMap f) (finiteEdgeLaw_reindex p hp f)

theorem infiniteGraphLaw_permute (p : HomProfile k) (hp : p ∈ limitProfiles k)
    (f : Equiv.Perm ℕ) :
    (infiniteGraphLaw p hp).map (fun x e => x (edgeMap f.toEmbedding e)) =
      infiniteGraphLaw p hp := infiniteGraphLaw_reindex p hp f.toEmbedding

end SingletonTransfer.Structure.InducedProfile
