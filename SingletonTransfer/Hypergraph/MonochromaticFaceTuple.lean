module

public import SingletonTransfer.Hypergraph.PairRootLabels

/-! An ordered tuple block with one root on all faces is a literal monochromatic-root edge. -/

@[expose] public section

namespace SingletonTransfer.KGraph

universe u
variable {k q : ℕ} {V : Type u} [LinearOrder V]

theorem monochromaticRoot_of_orderEmbedding (H : KGraph k V)
    (ρ : Face (k-1) V → Option (Fin q)) (hk : 0 < k)
    (f : Fin k ↪o V) (he : Finset.univ.map f.toEmbedding ∈ H.edges)
    {r : Fin q}
    (hr : ∀ i, ρ (Face.map f.toEmbedding (faceTuple Finset.univ (by simp) i)) = some r) :
    MonochromaticRoot H ρ := by
  refine ⟨Finset.univ.map f.toEmbedding,he,r,?_⟩
  intro s hs
  obtain ⟨i,hi⟩ := faceTuple_surjective (Finset.univ.map f.toEmbedding)
    (by simp) hk s hs
  have heq := congrFun (faceTuple_map Finset.univ (by simp) f) i
  change Face.map f.toEmbedding (faceTuple Finset.univ (by simp) i) =
    faceTuple (Finset.univ.map f.toEmbedding) (by simp) i at heq
  rw [← hi,← heq]
  exact hr i

end SingletonTransfer.KGraph
