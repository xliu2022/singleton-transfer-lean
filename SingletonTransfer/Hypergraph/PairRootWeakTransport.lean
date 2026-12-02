module

public import SingletonTransfer.Hypergraph.PairRootTransport

/-! The original edge-face pair-label condition is invariant under vertex relabelling. -/

@[expose] public section

namespace SingletonTransfer.KGraph

universe u v w z x
variable {k q : ℕ} {V : Type u} {W : Type v} {U : Type w}

theorem AllStarCopy.map [DecidableEq W] [DecidableEq U]
    {F : KGraph k V} {G : KGraph k W} {H : KGraph k U}
    {ρ : Face (k-1) W → Option (Fin q)} {σ : Face (k-1) U → Option (Fin q)}
    (h : AllStarCopy F G ρ) (g : Embedding G H)
    (hg : ∀ s, σ (Face.map ⟨g,g.injective⟩ s) = ρ s) : AllStarCopy F H σ := by
  obtain ⟨f,hf⟩ := h
  refine ⟨g.comp f,?_⟩
  intro e he s hs
  have hh := (hg (Face.map ⟨f,f.injective⟩ s)).trans (hf e he s hs)
  have hcomp : (⟨f,f.injective⟩ : V ↪ W).trans ⟨g,g.injective⟩ =
      (⟨g.comp f,(g.comp f).injective⟩ : V ↪ U) := by
    apply Function.Embedding.ext
    intro x
    rfl
  simpa only [Face.map_comp,hcomp] using hh

variable {ι : Type z} {C : ι → Type x}

theorem pairRootDichotomy.relabel [DecidableEq V] [DecidableEq W]
    {F : ∀ i, KGraph k (C i)} {H : KGraph k V}
    (h : pairRootDichotomy F H q) (e : V ≃ W) :
    pairRootDichotomy F (H.relabel e) q := by
  intro ρ
  rcases h (ρ ∘ Face.map e.toEmbedding) with hm | ⟨i,hi⟩
  · exact Or.inl (hm.relabel e ρ)
  · exact Or.inr ⟨i,hi.map (H.relabelEmbedding e) (fun _ => rfl)⟩

end SingletonTransfer.KGraph
