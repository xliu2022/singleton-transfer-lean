module

public import SingletonTransfer.Hypergraph.PartiteCopies

/-!
# Instance-independent actual partite copy sets

The finite copy set is unchanged by the computational choice of equality
on the original host. This explicit transport avoids unfolding large
regularity objects when the source construction uses classical equality.
-/

@[expose] public section

namespace SingletonTransfer.KGraph

universe u v

variable {k : ℕ} {J : Type u} [Fintype J] [DecidableEq J]
  {V : J → Type v} [∀ j, Fintype (V j)]

/-- Actual partite copies are independent of the host equality decision. -/
theorem partiteEmbeddingFunctions_decidableEq_eq
    (d₁ d₂ : DecidableEq (Sigma V)) (F : KGraph k J) (G : KGraph k (Sigma V)) :
    @partiteEmbeddingFunctions k J _ _ V _ d₁ F G =
      @partiteEmbeddingFunctions k J _ _ V _ d₂ F G :=
  congrArg (fun d => @partiteEmbeddingFunctions k J _ _ V _ d F G)
    (Subsingleton.elim d₁ d₂)

end SingletonTransfer.KGraph
