module

public import SingletonTransfer.Structure.SamplingPairGlue

/-! # The actual finite graph obtained by attaching one edge at each pair -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.Hypergraphon.PairAttachment

open KGraph Function
open scoped BigOperators

universe u v
variable {n : ℕ} {V : Type u} [Fintype V] [DecidableEq V]
variable {Ω : Type v} [MeasurableSpace Ω]

attribute [local instance] Classical.propDecidable

def graph (Q : KGraph (n+3) V) : KGraph (n+3) (Vertex n V) where
  edges := Q.edges.image (fun e => e.image (oldEmbedding : V ↪ Vertex n V)) ∪
    Finset.univ.image (fun p : Pair V => tupleEdge (edgeEmbedding (n := n) p))
  uniform := by
    intro e he
    rcases Finset.mem_union.mp he with he | he
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
      rw [Finset.card_image_of_injective _ oldEmbedding.injective]
      exact Q.uniform d hd
    · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp he
      exact tupleEdge_card _ (edgeEmbedding p).injective

def inclusion (Q : KGraph (n+3) V) : KGraph.Embedding Q (graph Q) where
  toFun := oldEmbedding
  injective := oldEmbedding.injective
  map_edge e he := Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e, he, rfl⟩)

theorem addedEdge_mem (Q : KGraph (n+3) V) (p : Pair V) :
    tupleEdge (edgeEmbedding (n := n) p) ∈ (graph Q).edges :=
  Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩)

/-- Every old pair is covered in this concrete finite extension. -/
theorem coversPairs (Q : KGraph (n+3) V) :
    Palette.CoversPairs (graph Q).toPalette (inclusion Q).toHom.toPalette := by
  intro x y hxy
  let p : Pair V := ⟨(x, y), hxy⟩
  exact ⟨0, 1, Fin.zero_ne_one, edgeTuple p,
    KGraph.mem_toPalette.mpr (addedEdge_mem Q p), rfl, rfl⟩

/-- The manuscript's literal completion maps into this labelled completion;
adding both orientations does not change the positivity argument. -/
theorem canonical_completion_hom [LinearOrder V] (Q : KGraph (n+3) V) :
    Nonempty (Palette.Hom
      (Palette.CanonicalPairExtension.palette Q.toPalette (by omega)) (graph Q).toPalette) := by
  obtain ⟨f, _⟩ := Palette.CanonicalPairExtension.exists_extension_of_coversPairs
    (by omega : 2 ≤ n+3) (inclusion Q).toHom.toPalette (coversPairs Q) (graph Q).toPalette_symmetric
  exact ⟨f⟩

omit [Fintype V] [DecidableEq V] in
theorem homIntegrand_pos_iff (W : Hypergraphon (n+3) Ω) (Q : KGraph (n+3) V)
    (x : Coordinates (n+3) V Ω) :
    0 < W.homIntegrand Q x ↔
      ∀ (e : Finset V) (he : e ∈ Q.edges), 0 < W.edgeValue ⟨e, Q.uniform e he⟩ x := by
  constructor
  · intro h e he
    have hne := Finset.prod_ne_zero_iff.mp (ne_of_gt h) (⟨e, he⟩ : Q.edges) (Finset.mem_univ _)
    exact lt_of_le_of_ne (W.nonneg _) (Ne.symm hne)
  · intro h
    exact Finset.prod_pos (fun e _ => h e.val e.property)

/-- A positive base product and positive attachment values give a positive
integrand of the actual enlarged graph, with every coordinate shared correctly. -/
theorem homIntegrand_glue_pos (W : Hypergraphon (n+3) Ω) (Q : KGraph (n+3) V)
    (x : GlueSpace n V Ω) (hQ : 0 < W.homIntegrand Q x.1.1)
    (hnew : ∀ p : Pair V, 0 < W.value (pairCoordinates (x.1.1.1 p.val.1)
      (x.1.1.1 p.val.2) (overwritePairCoordinate (x.1.1.2 (pairFace p)) (x.1.2 p)))) :
    0 < W.homIntegrand (graph Q) (glue x) := by
  apply (homIntegrand_pos_iff W (graph Q) (glue x)).mpr
  intro e he
  rcases Finset.mem_union.mp he with he | he
  · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
    have heq := W.edgeValue_restrict oldEmbedding ⟨d, Q.uniform d hd⟩ (glue x)
    rw [restrict_glue_old] at heq
    have hp := (homIntegrand_pos_iff W Q x.1.1).mp hQ d hd
    rw [heq] at hp
    simpa only [Finset.map_eq_image] using hp
  · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp he
    rw [W.edgeValue_eq_of_enumeration _ (edgeEmbedding p) rfl, restrict_glue_edge]
    exact hnew p

end SingletonTransfer.Structure.Hypergraphon.PairAttachment
