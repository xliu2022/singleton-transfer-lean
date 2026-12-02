module

public import SingletonTransfer.Hypergraph.Relabel
public import Mathlib.Logic.Equiv.Fintype

/-! # Adding isolated vertices preserves eventual injective containment -/

@[expose] public section

namespace SingletonTransfer.KGraph

universe u v w

variable {k : ℕ} {V : Type u} {W : Type v} {U : Type w}
  [DecidableEq V] [DecidableEq W] [DecidableEq U]

/-- Move every old edge along an embedding and leave all remaining vertices
isolated. -/
def pad (F : KGraph k V) (e : V ↪ W) : KGraph k W where
  edges := F.edges.image fun E => E.image e
  uniform := by
    intro E hE
    obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hE
    rw [Finset.card_image_of_injective _ e.injective]
    exact F.uniform D hD

def padEmbedding (F : KGraph k V) (e : V ↪ W) : Embedding F (F.pad e) where
  toFun := e
  injective := e.injective
  map_edge E hE := Finset.mem_image.mpr ⟨E, hE, rfl⟩

omit [DecidableEq V] in
theorem pad_has_edge (F : KGraph k V) (e : V ↪ W) (hF : F.edges.Nonempty) :
    (F.pad e).edges.Nonempty := hF.image _

omit [DecidableEq V] in
/-- An actual copy extends over all padded isolates once the host is large
enough. A finite permutation aligns an arbitrary injection with the copy. -/
theorem Embedding.exists_pad_extension [Fintype V] [Fintype W] [Fintype U]
    {F : KGraph k V} {G : KGraph k U} (g : Embedding F G) (e : V ↪ W)
    (hsize : Fintype.card W ≤ Fintype.card U) :
    ∃ g' : Embedding (F.pad e) G, ∀ v, g' (e v) = g v := by
  classical
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le hsize
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair
    (fun v => j (e v)) (fun v => g v) (j.injective.comp e.injective) g.injective
  let g' : Embedding (F.pad e) G := {
    toFun := fun w => σ (j w)
    injective := σ.injective.comp j.injective
    map_edge := by
      intro E hE
      obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hE
      have heq : (D.image e).image (fun w => σ (j w)) = D.image g := by
        rw [Finset.image_image]
        apply Finset.image_congr
        intro v _
        exact hσ v
      rw [heq]
      exact g.map_edge D hD }
  exact ⟨g', hσ⟩

omit [DecidableEq V] in
theorem nonempty_embedding_pad_iff [Fintype V] [Fintype W] [Fintype U]
    (F : KGraph k V) (G : KGraph k U) (e : V ↪ W)
    (hsize : Fintype.card W ≤ Fintype.card U) :
    Nonempty (Embedding (F.pad e) G) ↔ Nonempty (Embedding F G) := by
  constructor
  · rintro ⟨g⟩
    exact ⟨g.comp (F.padEmbedding e)⟩
  · rintro ⟨g⟩
    obtain ⟨g', _⟩ := g.exists_pad_extension e hsize
    exact ⟨g'⟩

end SingletonTransfer.KGraph
