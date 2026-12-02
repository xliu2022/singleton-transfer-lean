module

public import SingletonTransfer.Palette.Product
public import SingletonTransfer.Palette.Embeddings

/-! Actual finite product embeddings under a bijection of named factors. -/

@[expose] public section

namespace SingletonTransfer.Palette

universe u v w
variable {I : Type u} {J : Type v} {V : Type w} {k : ℕ}
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype V] [DecidableEq V]

def productReindexEmbedding (P : I → Palette k V) (e : I ≃ J) :
    Embedding (pi (fun j => P (e.symm j))) (pi P) where
  toFun x i := x (e i)
  injective := by
    intro x y h
    funext j
    have hh := congrArg (fun z : I → V => z (e.symm j)) h
    simpa only [Equiv.apply_symm_apply] using hh
  map_tuple := by
    intro t ht
    apply mem_pi.mpr
    intro i
    change (fun j => t j (e i)) ∈ (P i).tuples
    simpa only [Equiv.symm_apply_apply] using (mem_pi.mp ht) (e i)

end SingletonTransfer.Palette
