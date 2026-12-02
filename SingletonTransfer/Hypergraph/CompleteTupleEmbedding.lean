module

public import SingletonTransfer.Hypergraph.MixtureCliqueSampling

/-! # Actual graph embeddings into ordered complete tuples -/

@[expose] public section

namespace SingletonTransfer.KGraph

universe u v

variable {k T : ℕ} {V : Type u} {A : Type v}
  [DecidableEq V] [Fintype A] [DecidableEq A]

def Embedding.intoCompleteTuple (F : KGraph k V) (G : KGraph k A)
    (t : Fin T → A) (ht : Function.Injective t)
    (hcl : Palette.IsCompleteTuple G.toPalette t) (e : V ↪ Fin T) : Embedding F G where
  toFun := t ∘ e
  injective := ht.comp e.injective
  map_edge := by
    intro E hE
    let a := enumerate E (F.uniform E hE)
    have ha : tupleEdge a = E := tupleEdge_enumerate E (F.uniform E hE)
    have hinj : Function.Injective a := injective_of_tupleEdge_card (by rw [ha, F.uniform E hE])
    let aE : Fin k ↪ V := ⟨a, hinj⟩
    have hedge := hcl (aE.trans e)
    rw [mem_toPalette] at hedge
    have heq : tupleEdge (t ∘ (aE.trans e)) = E.image (t ∘ e) := by
      rw [← ha, ← tupleEdge_comp]
      rfl
    exact heq ▸ hedge

end SingletonTransfer.KGraph
