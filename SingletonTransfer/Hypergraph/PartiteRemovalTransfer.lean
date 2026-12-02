module

public import SingletonTransfer.Hypergraph.PartiteCopies

/-!
# Pulling actual partite deletions back to the original graph

An original edge is removed if any of its part-labelled copies was
removed. Its deleted set is an image of the actual partite deleted set,
so no additional edge-count factor is needed. Every surviving original
embedding would give a surviving copy in the prescribed parts.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.KGraph

universe u v

attribute [local instance] Classical.propDecidable

variable {k : ℕ} {J : Type u} [Fintype J] [DecidableEq J]
  {W : Type v} [Fintype W] [DecidableEq W]

/-- Delete every original edge represented by a genuinely deleted partite edge. -/
def pullPartiteDeletion (G : KGraph k W) (H : KGraph k (Σ _ : J, W)) : KGraph k W where
  edges := G.edges \ (((G.partiteClone J).edges \ H.edges).image (fun E =>
    E.image (fun x : Σ _ : J, W => x.2)))
  uniform := fun e he => G.uniform e (Finset.mem_sdiff.mp he).1

theorem pullPartiteDeletion_edges_subset (G : KGraph k W) (H : KGraph k (Σ _ : J, W)) :
    (G.pullPartiteDeletion H).edges ⊆ G.edges := Finset.sdiff_subset

/-- Each deleted original edge has an actual deleted partite witness. -/
theorem card_pullPartiteDeletion_removed_le
    (G : KGraph k W) (H : KGraph k (Σ _ : J, W)) :
    (G.edges \ (G.pullPartiteDeletion H).edges).card ≤
      ((G.partiteClone J).edges \ H.edges).card := by
  have hsub : G.edges \ (G.pullPartiteDeletion H).edges ⊆
      ((G.partiteClone J).edges \ H.edges).image
        (fun E => E.image (fun x : Σ _ : J, W => x.2)) := by
    intro e he
    have heG := (Finset.mem_sdiff.mp he).1
    have hen := (Finset.mem_sdiff.mp he).2
    by_contra hnot
    exact hen (Finset.mem_sdiff.mpr ⟨heG, hnot⟩)
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le)

/-- An actual embedding left in the original graph gives an actual
part-preserving embedding left in the cleaned partite host. -/
theorem Embedding.label_mem_after_partite_deletion
    {F : KGraph k J} {G : KGraph k W} {H : KGraph k (Σ _ : J, W)}
    (f : Embedding F (G.pullPartiteDeletion H)) :
    labelPartiteFunction (fun j => f j) ∈ partiteEmbeddingFunctions F H := by
  apply mem_partiteEmbeddingFunctions.mpr
  refine ⟨labelPartiteFunction_injective _, ?_, fun _ => rfl⟩
  intro e he
  have heclean := f.map_edge e he
  have heG : e.image (fun j => f j) ∈ G.edges :=
    (Finset.mem_sdiff.mp heclean).1
  have heclone : e.image (labelPartiteFunction (fun j => f j)) ∈ (G.partiteClone J).edges := by
    apply mem_partiteClone.mpr
    refine ⟨?_, ?_, crossing_image_labelPartiteFunction e _⟩
    · exact (Finset.card_image_of_injective e (labelPartiteFunction_injective _)).trans
        (F.uniform e he)
    · simpa only [Finset.image_image, labelPartiteFunction, Function.comp_def] using heG
  by_contra hmissing
  apply (Finset.mem_sdiff.mp heclean).2
  apply Finset.mem_image.mpr
  refine ⟨e.image (labelPartiteFunction (fun j => f j)),
    Finset.mem_sdiff.mpr ⟨heclone, hmissing⟩, ?_⟩
  simp only [Finset.image_image, labelPartiteFunction, Function.comp_def]

/-- Eliminating all prescribed partite copies eliminates all original copies. -/
theorem pullPartiteDeletion_free (F : KGraph k J) (G : KGraph k W)
    (H : KGraph k (Σ _ : J, W)) (hH : partiteEmbeddingFunctions F H = ∅) :
    ¬ Nonempty (Embedding F (G.pullPartiteDeletion H)) := by
  rintro ⟨f⟩
  have h := f.label_mem_after_partite_deletion
  rw [hH] at h
  exact Finset.notMem_empty _ h

end SingletonTransfer.KGraph
