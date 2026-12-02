module

public import SingletonTransfer.Theorems.DenseCopies
public import SingletonTransfer.Hypergraph.Relabel

/-! # Actual labelled copy counts under source relabelling -/

@[expose] public section

namespace SingletonTransfer.KGraph

universe u v w

variable {k : ℕ} {V : Type u} {W : Type v} {U : Type w}
  [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  [Fintype U] [DecidableEq U]

theorem embeddingFunctions_relabel_source (F : KGraph k V) (e : V ≃ W) (G : KGraph k U) :
    (embeddingFunctions (F.relabel e) G).card = (embeddingFunctions F G).card := by
  apply Finset.card_bij (fun x _ => x ∘ e)
  · intro x hx
    exact ((embeddingOfMem hx).comp (F.relabelEmbedding e)).mem_embeddingFunctions
  · intro x _ y _ h
    funext w
    simpa using congrFun h (e.symm w)
  · intro y hy
    refine ⟨y ∘ e.symm, ?_, ?_⟩
    · exact ((embeddingOfMem hy).comp (F.relabelInverseEmbedding e)).mem_embeddingFunctions
    · funext v
      simp

omit [Fintype V] [Fintype W] [Fintype U] in
theorem free_relabel_source (F : KGraph k V) (e : V ≃ W) (G : KGraph k U) :
    G.Free (F.relabel e) ↔ G.Free F := by
  constructor
  · intro hfree hf
    obtain ⟨f⟩ := hf
    exact hfree ⟨f.comp (F.relabelInverseEmbedding e)⟩
  · intro hfree hf
    obtain ⟨f⟩ := hf
    exact hfree ⟨f.comp (F.relabelEmbedding e)⟩

end SingletonTransfer.KGraph
