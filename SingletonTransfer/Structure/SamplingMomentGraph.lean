module

public import SingletonTransfer.Structure.SamplingMomentGlue
public import SingletonTransfer.Hypergraph.CategoricalProduct

/-!
# The enlarged finite graph and its actual kernel integrand

The ordinary edge set splits into old edges and one new edge for every
attachment.  Their coordinate restrictions give an exact factorization of
the homomorphism integrand, including repeated endpoint pairs.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Structure.Hypergraphon.MomentAttachment

open MeasureTheory Sampling KGraph Function
open scoped BigOperators unitInterval

universe u v w
variable {n : ℕ} {V : Type u} {T : Type v}
  [Fintype V] [Fintype T] [DecidableEq V] [DecidableEq T]
variable {Ω : Type w} [MeasurableSpace Ω]

attribute [local instance] Classical.propDecidable

def attachmentEdge (endpoints : T → Pair V) (i : T) : Finset (Vertex n V T) :=
  pairMomentEdge (fun j => (endpoints j).val.1) (fun j => (endpoints j).val.2) i

def graph (A : KGraph (n + 3) V) (endpoints : T → Pair V) : KGraph (n + 3) (Vertex n V T) :=
  pairMomentPattern A (fun j => (endpoints j).val.1) (fun j => (endpoints j).val.2)
    (fun j => (endpoints j).property)

omit [Fintype V] [Fintype T] [MeasurableSpace Ω] in
theorem mem_attachmentEdge_fresh (endpoints : T → Pair V) (i j : T) (l : Fin (n + 1)) :
    Sum.inr (j, l) ∈ attachmentEdge endpoints i ↔ j = i := by
  simp [attachmentEdge, pairMomentEdge, eq_comm]

omit [Fintype V] [Fintype T] [MeasurableSpace Ω] in
theorem attachmentEdge_injective (endpoints : T → Pair V) :
    Function.Injective (attachmentEdge (n := n) endpoints) := by
  intro i j hij
  have hi : Sum.inr (i, (0 : Fin (n + 1))) ∈ attachmentEdge endpoints i :=
    (mem_attachmentEdge_fresh endpoints i i 0).mpr rfl
  rw [hij] at hi
  exact (mem_attachmentEdge_fresh endpoints j i 0).mp hi

omit [Fintype V] [Fintype T] [MeasurableSpace Ω] in
theorem dataEdge_ne_attachmentEdge (endpoints : T → Pair V) (e : Finset V) (i : T) :
    e.image (Sum.inl : V → Vertex n V T) ≠ attachmentEdge endpoints i := by
  intro he
  have hi : Sum.inr (i, (0 : Fin (n + 1))) ∈ attachmentEdge endpoints i :=
    (mem_attachmentEdge_fresh endpoints i i 0).mpr rfl
  rw [← he] at hi
  obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hi
  exact Sum.inl_ne_inr hv

omit [Fintype V] [Fintype T] [MeasurableSpace Ω] in
theorem tupleEdge_attachment (endpoints : T → Pair V) (i : T) :
    KGraph.tupleEdge (edgeEmbedding (n := n) endpoints i) = attachmentEdge endpoints i := by
  change KGraph.tupleEdge (edgeTuple endpoints i) = _
  rw [edgeTuple, KGraph.tupleEdge_cons, KGraph.tupleEdge_cons]
  rfl

omit [MeasurableSpace Ω] in
def edgeIndex (A : KGraph (n + 3) V) (endpoints : T → Pair V) :
    A.edges ⊕ T → (graph A endpoints).edges
  | Sum.inl e => ⟨e.val.image Sum.inl,
      (mem_pairMomentPattern _ _ _ _ _).mpr (Or.inl ⟨e.val, e.property, rfl⟩)⟩
  | Sum.inr i => ⟨attachmentEdge endpoints i,
      (mem_pairMomentPattern _ _ _ _ _).mpr (Or.inr ⟨i, rfl⟩)⟩

omit [MeasurableSpace Ω] in
/-- No two attachment edges are identified, even if their old endpoint pairs coincide. -/
def edgeIndexEquiv (A : KGraph (n + 3) V) (endpoints : T → Pair V) :
    A.edges ⊕ T ≃ (graph A endpoints).edges :=
  Equiv.ofBijective (edgeIndex A endpoints) (by
    constructor
    · intro a b hab
      have he := congrArg Subtype.val hab
      cases a with
      | inl a =>
        cases b with
        | inl b =>
          exact congrArg Sum.inl
            (Subtype.ext (Finset.image_injective Sum.inl_injective he))
        | inr b => exact (dataEdge_ne_attachmentEdge endpoints a.val b he).elim
      | inr a =>
        cases b with
        | inl b => exact (dataEdge_ne_attachmentEdge endpoints b.val a he.symm).elim
        | inr b => exact congrArg Sum.inr (attachmentEdge_injective endpoints he)
    · intro e
      rcases (mem_pairMomentPattern _ _ _ _ e.val).mp e.property with
        ⟨s, hs, hse⟩ | ⟨i, hie⟩
      · exact ⟨Sum.inl ⟨s, hs⟩, Subtype.ext hse⟩
      · exact ⟨Sum.inr i, Subtype.ext hie⟩)

omit [Fintype V] in
/-- Exact pointwise factorization over the old graph and the independent fresh edges. -/
theorem homIntegrand_graph (W : Hypergraphon (n + 3) Ω) (A : KGraph (n + 3) V)
    (endpoints : T → Pair V) (x : Coordinates (n + 3) (Vertex n V T) Ω) :
    W.homIntegrand (graph A endpoints) x =
      W.homIntegrand A (restrict oldEmbedding x) *
        ∏ i : T, W.value (restrict (edgeEmbedding endpoints i) x) := by
  let F : (graph A endpoints).edges → ℝ := fun e =>
    W.edgeValue ⟨e.val, (graph A endpoints).uniform e.val e.property⟩ x
  change (∏ e, F e) = _
  rw [← (edgeIndexEquiv A endpoints).prod_comp F, Fintype.prod_sum_type]
  congr 1
  · unfold homIntegrand
    apply Finset.prod_congr rfl
    intro e _
    rw [edgeValue_restrict]
    change W.edgeValue ⟨e.val.image Sum.inl, _⟩ x = _
    congr 1
    apply Subtype.ext
    exact (Finset.map_eq_image oldEmbedding e.val).symm
  · apply Finset.prod_congr rfl
    intro i _
    change W.edgeValue ⟨attachmentEdge endpoints i, _⟩ x = _
    exact W.edgeValue_eq_of_enumeration _ (edgeEmbedding endpoints i)
      (tupleEdge_attachment endpoints i) x

omit [Fintype V] in
/-- Under the gluing map, only the base sample and each block's own completion remain. -/
theorem homIntegrand_graph_glue (W : Hypergraphon (n + 3) Ω) (A : KGraph (n + 3) V)
    (endpoints : T → Pair V) (x : GlueSpace n V T Ω) :
    W.homIntegrand (graph A endpoints) (glue endpoints x) =
      W.homIntegrand A x.1.1 * ∏ i : T,
        W.value (pairCoordinates (x.1.1.1 (endpoints i).val.1) (x.1.1.1 (endpoints i).val.2)
          (overwritePairCoordinate (x.1.1.2 (pairFace endpoints i)) (x.1.2 i))) := by
  rw [homIntegrand_graph, restrict_glue_old]
  simp_rw [restrict_glue_edge]

end SingletonTransfer.Structure.Hypergraphon.MomentAttachment
