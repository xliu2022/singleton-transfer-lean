module

public import SingletonTransfer.Structure.SamplingSelectedAttachment
public import SingletonTransfer.Structure.SamplingDisjointGraph

/-!
# Selected pair attachments force the colors prescribed by an anchor

A pair-covered anchor and a target of the same vertex and edge counts give
an actual isomorphism on the anchor.  Attaching an edge between each pair of
different prescribed labels then excludes every other color at every old
vertex.  In particular a further tested edge must already be an anchor edge.
The argument concerns finite graphs and their actual homomorphisms only.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.Hypergraphon.PairAttachment

open KGraph Palette Function

universe u v w
variable {V : Type u} {A : Type v} {D : Type w}
  [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
  [Fintype D] [DecidableEq D]

attribute [local instance] Classical.propDecidable

/-- All ordered pairs whose prescribed class labels differ. -/
def differentLabelPairs (labels : V → A) : Finset (Pair V) :=
  Finset.univ.filter (fun p => labels p.val.1 ≠ labels p.val.2)

omit [Fintype A] in
@[simp] theorem mem_differentLabelPairs (labels : V → A) (p : Pair V) :
    p ∈ differentLabelPairs labels ↔ labels p.val.1 ≠ labels p.val.2 := by
  simp only [differentLabelPairs, Finset.mem_filter, Finset.mem_univ, true_and]

omit [Fintype A] [Fintype D] in
/-- Once the anchor colors exhaust the target, every old vertex has its
prescribed anchor color. -/
theorem color_eq_anchor (E : KGraph 3 V) (H : KGraph 3 D)
    (labels : V → A) (anchor : A ↪ V)
    (hlabels : ∀ a, labels (anchor a) = a)
    (g : KGraph.Hom (graphOn E (differentLabelPairs labels)) H)
    (e : A ≃ D) (he : ∀ a, g (oldEmbedding (anchor a)) = e a) (v : V) :
    g (oldEmbedding v) = e (labels v) := by
  let a := e.symm (g (oldEmbedding v))
  by_contra hne
  have hla : labels v ≠ a := by
    intro h
    apply hne
    rw [h]
    exact (e.apply_symm_apply _).symm
  have hva : v ≠ anchor a := by
    intro h
    exact hla (h ▸ hlabels a)
  let p : Pair V := ⟨(v, anchor a), hva⟩
  have hp : p ∈ differentLabelPairs labels := by
    rw [mem_differentLabelPairs]
    change labels v ≠ labels (anchor a)
    rwa [hlabels]
  have hx : oldEmbedding v ∈ tupleEdge (edgeEmbedding (n := 0) p) :=
    mem_tupleEdge.mpr ⟨0, rfl⟩
  have hy : oldEmbedding (anchor a) ∈ tupleEdge (edgeEmbedding (n := 0) p) :=
    mem_tupleEdge.mpr ⟨1, rfl⟩
  apply hva
  apply oldEmbedding.injective
  apply g.injective_on_edge (addedEdgeOn_mem E (differentLabelPairs labels) p hp) hx hy
  rw [he]
  exact (e.apply_symm_apply _).symm

/-- Every edge of the base graph respects the prescribed anchor labels.
Pair coverage, equal orders, and equal edge counts are checked on the actual
anchor and target, rather than supplied as an isomorphism assumption. -/
theorem label_preserves_edges_of_anchor
    (Q : KGraph 3 A) (E : KGraph 3 V) (H : KGraph 3 D)
    (anchor : KGraph.Embedding Q E) (labels : V → A)
    (hlabels : ∀ a, labels (anchor a) = a)
    (hQ : PairCoveredOn Q.toPalette Finset.univ)
    (hcard : Fintype.card A = Fintype.card D)
    (hcount : Q.edges.card = H.edges.card)
    (g : KGraph.Hom (graphOn E (differentLabelPairs labels)) H) :
    ∀ s ∈ E.edges, s.image labels ∈ Q.edges := by
  let g₀ : KGraph.Hom E H := g.comp (inclusionOn E (differentLabelPairs labels)).toHom
  let f : KGraph.Hom Q H := g₀.comp anchor.toHom
  have hinj : Function.Injective f := by
    intro a b hab
    by_contra hne
    obtain ⟨t, ht, _, ha, hb⟩ := hQ a (Finset.mem_univ _) b (Finset.mem_univ _) hne
    exact hne (f.injective_on_edge (mem_toPalette.mp ht)
      (mem_tupleEdge.mpr ha) (mem_tupleEdge.mpr hb) hab)
  have hsurj : Function.Surjective f :=
    (Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq hcard)).mp hinj
  let e : A ≃ D := Equiv.ofBijective f ⟨hinj, hsurj⟩
  have hrel : Q.relabel e = H := by
    apply KGraph.ext
    apply Finset.eq_of_subset_of_card_le
    · intro s hs
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hs
      exact f.map_edge d hd
    · rw [card_edges_relabel, hcount]
  have hcolor (v : V) : g₀ v = e (labels v) :=
    color_eq_anchor E H labels ⟨anchor, anchor.injective⟩ hlabels g e (fun _ => rfl) v
  intro s hs
  have hh := g₀.map_edge s hs
  have himage : s.image g₀ = (s.image labels).image e := by
    rw [Finset.image_image]
    apply Finset.image_congr
    intro v _
    exact hcolor v
  rw [himage, ← hrel] at hh
  exact (mem_edges_relabel Q e _).mp hh

/-- The prescribed label map is itself a genuine graph homomorphism. -/
def forcedLabelHom
    (Q : KGraph 3 A) (E : KGraph 3 V) (H : KGraph 3 D)
    (anchor : KGraph.Embedding Q E) (labels : V → A)
    (hlabels : ∀ a, labels (anchor a) = a)
    (hQ : PairCoveredOn Q.toPalette Finset.univ)
    (hcard : Fintype.card A = Fintype.card D)
    (hcount : Q.edges.card = H.edges.card)
    (g : KGraph.Hom (graphOn E (differentLabelPairs labels)) H) : KGraph.Hom E Q where
  toFun := labels
  map_edge := label_preserves_edges_of_anchor Q E H anchor labels hlabels hQ hcard hcount g

/-- Testing one additional actual edge forces its prescribed triple to be
an edge of the anchor, even when its prescribed labels repeat. -/
theorem tupleEdge_mem_of_disjoint_edge_attachment_hom
    (Q : KGraph 3 A) (H : KGraph 3 D)
    (hQ : PairCoveredOn Q.toPalette Finset.univ)
    (hcard : Fintype.card A = Fintype.card D)
    (hcount : Q.edges.card = H.edges.card) (f : Fin 3 → A)
    (g : KGraph.Hom
      (graphOn (Q.disjointSum (edgeGraph 3)) (differentLabelPairs (Sum.elim id f))) H) :
    tupleEdge f ∈ Q.edges := by
  let anchor : KGraph.Embedding Q (Q.disjointSum (edgeGraph 3)) := {
    toFun := Sum.inl
    injective := Sum.inl_injective
    map_edge := fun s hs => Finset.mem_union_left _ (Finset.mem_image.mpr ⟨s, hs, rfl⟩) }
  have h := label_preserves_edges_of_anchor Q (Q.disjointSum (edgeGraph 3)) H
    anchor (Sum.elim id f) (fun _ => rfl) hQ hcard hcount g
    (Finset.univ.image Sum.inr)
    (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨Finset.univ,
      Finset.mem_singleton_self _, rfl⟩))
  simpa only [Finset.image_image, Function.comp_def, Sum.elim_inr, tupleEdge] using h

end SingletonTransfer.Structure.Hypergraphon.PairAttachment
