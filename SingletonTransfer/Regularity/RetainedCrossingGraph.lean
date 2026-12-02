module

public import SingletonTransfer.Regularity.EmbeddedPartiteGraph
public import SingletonTransfer.Regularity.NestedHostRetention

/-!
# Original crossing edges outside the retained partite graph

When every retained class lies in one original part, an original crossing
edge with all vertices retained is automatically crossing among the new
classes. Thus its failure to occur in the actual retained graph is charged
to an actual discarded vertex. Adding local cleaning costs counts every
deleted original edge without any hidden representation loss.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

open scoped BigOperators
open PartiteComplex LocalVertices VertexRefinement

universe u v w z

attribute [local instance] Classical.propDecidable

variable {I : Type u} [Fintype I] {V : I → Type v} [∀ i, Fintype (V i)]
  {J : Type w} [Fintype J] {W : J → Type z} [∀ j, Fintype (W j)] {k : ℕ}

/-- Every retained original crossing edge has its actual fine-class
assignment representation. -/
theorem mem_retainedCrossingGraph
    (embed : Sigma W ↪ Sigma V) (parent : J → I)
    (hparent : ∀ x, (embed x).fst = parent x.fst)
    (G : KGraph k (Sigma V)) (E : Finset (Sigma V))
    (hE : E ∈ G.edges) (hcross : Crossing E)
    (hretained : ∀ v ∈ E, v ∉ embeddingDiscard embed) :
    E ∈ (embeddedPartiteGraph embed (fun e : Face k J => hostRelation (G.clone embed) e.val)).edges := by
  let D : Finset (Sigma W) := Finset.univ.filter fun x => embed x ∈ E
  have hDimage : D.image embed = E := by
    ext y
    constructor
    · rintro hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      exact (Finset.mem_filter.mp hx).2
    · intro hy
      have hx : ∃ x, embed x = y := by
        simpa only [mem_embeddingDiscard, not_not] using hretained y hy
      obtain ⟨x, rfl⟩ := hx
      exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩, rfl⟩
  have hDcross : Crossing D := by
    intro x hx y hy hxy
    apply embed.injective
    apply hcross (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
    rw [hparent, hparent, hxy]
  have hDcard : D.card = k := by
    rw [← Finset.card_image_of_injective D embed.injective, hDimage]
    exact G.uniform E hE
  let e : Face k J := ⟨clusterSupport D, hDcross.card_support.trans hDcard⟩
  let a : CrossingSets (V := W) e.val := ⟨D, hDcross, rfl⟩
  have hlocal : a.assignment ∈ hostRelation (G.clone embed) e.val := by
    apply (mem_hostRelation _ _ _).mpr
    rw [CrossingSets.toEdge_assignment]
    apply KGraph.mem_clone.mpr
    exact ⟨hDcard, hDimage.symm ▸ hE⟩
  apply (mem_embeddedPartiteGraph embed _ E).mpr
  exact ⟨e, a.assignment, hlocal, by rw [CrossingSets.toEdge_assignment]; exact hDimage⟩

/-- All original crossing edges missed by the retained graph touch the
actual discarded vertex set. -/
theorem outside_retainedCrossingGraph_subset
    (embed : Sigma W ↪ Sigma V) (parent : J → I)
    (hparent : ∀ x, (embed x).fst = parent x.fst)
    (G : KGraph k (Sigma V)) (hcross : ∀ E ∈ G.edges, Crossing E) :
    G.edges \ (embeddedPartiteGraph embed (fun e : Face k J => hostRelation (G.clone embed) e.val)).edges ⊆
      G.edges.filter (fun E => ∃ v ∈ E, v ∈ embeddingDiscard embed) := by
  intro E hE
  obtain ⟨hG, hnot⟩ := Finset.mem_sdiff.mp hE
  apply Finset.mem_filter.mpr
  refine ⟨hG, ?_⟩
  by_contra hnone
  apply hnot
  apply mem_retainedCrossingGraph embed parent hparent G E hG (hcross E hG)
  intro v hv hdiscard
  exact hnone ⟨v, hv, hdiscard⟩

/-- The full actual deletion budget is the discarded-vertex contribution
plus the exact sum of local original-edge deletions. -/
theorem card_removed_embeddedPartiteGraph_le
    (embed : Sigma W ↪ Sigma V) (parent : J → I)
    (hparent : ∀ x, (embed x).fst = parent x.fst)
    (G : KGraph k (Sigma V)) (hcross : ∀ E ∈ G.edges, Crossing E)
    (R : ∀ e : Face k J, Finset (LocalVertices W e.val)) :
    ((G.edges \ (embeddedPartiteGraph embed R).edges).card : ℝ) ≤
      (G.edges.filter (fun E => ∃ v ∈ E, v ∈ embeddingDiscard embed)).card +
        ∑ e : Face k J, ((hostRelation (G.clone embed) e.val \ R e).card : ℝ) := by
  let H := embeddedPartiteGraph embed (fun e : Face k J => hostRelation (G.clone embed) e.val)
  have hsub : G.edges \ (embeddedPartiteGraph embed R).edges ⊆
      (G.edges \ H.edges) ∪ (H.edges \ (embeddedPartiteGraph embed R).edges) := by
    intro E hE
    obtain ⟨hG, hnot⟩ := Finset.mem_sdiff.mp hE
    by_cases hH : E ∈ H.edges
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hH, hnot⟩)
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hG, hH⟩)
  have hcount := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hdiscard := Finset.card_le_card
    (outside_retainedCrossingGraph_subset embed parent hparent G hcross)
  have hlocal := card_embeddedPartiteGraph_sdiff embed
    (fun e : Face k J => hostRelation (G.clone embed) e.val) R
  have hnat : (G.edges \ (embeddedPartiteGraph embed R).edges).card ≤
      (G.edges.filter (fun E => ∃ v ∈ E, v ∈ embeddingDiscard embed)).card +
        ∑ e : Face k J, (hostRelation (G.clone embed) e.val \ R e).card := by
    exact hcount.trans (Nat.add_le_add hdiscard hlocal.le)
  exact_mod_cast hnat

end SingletonTransfer.Regularity
