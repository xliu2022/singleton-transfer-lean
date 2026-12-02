module

public import SingletonTransfer.Hypergraph.CategoricalProduct

/-! # Actual embeddings into a categorical product from separating projections -/

@[expose] public section

namespace SingletonTransfer.KGraph

universe u v w

variable {ι : Type u} {V : ι → Type v} {W : Type w}
  [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] [DecidableEq W]
  {k : ℕ}

def Hom.pi {H : KGraph k W} {G : ∀ i, KGraph k (V i)}
    (f : ∀ i, Hom H (G i)) : Hom H (KGraph.pi G) where
  toFun x i := f i x
  map_edge := by
    intro e he
    let t := enumerate e (H.uniform e he)
    have ht : tupleEdge t = e := tupleEdge_enumerate e (H.uniform e he)
    rw [← ht, ← tupleEdge_comp, mem_tupleEdge_pi]
    intro i
    change tupleEdge ((f i) ∘ t) ∈ (G i).edges
    rw [tupleEdge_comp]
    exact (f i).map_edge _ (ht.symm ▸ he)

def Embedding.intoPi {H : KGraph k W} {G : ∀ i, KGraph k (V i)}
    (f : ∀ i, Hom H (G i))
    (hsep : ∀ x y, (∀ i, f i x = f i y) → x = y) : Embedding H (KGraph.pi G) where
  toHom := Hom.pi f
  injective := fun x y h => hsep x y (fun i => congrFun h i)

/-- Every source vertex has an auxiliary coordinate. In that coordinate,
auxiliary injectivity and core/auxiliary separation distinguish it from
every other source vertex, even when core projections repeat. -/
def Embedding.intoPi_of_auxiliary {H : KGraph k W} {G : ∀ i, KGraph k (V i)}
    (f : ∀ i, Hom H (G i)) (Aux : ι → W → Prop)
    (hcover : ∀ x, ∃ i, Aux i x)
    (hinj : ∀ i x y, Aux i x → Aux i y → f i x = f i y → x = y)
    (hdisj : ∀ i x y, Aux i x → ¬ Aux i y → f i x ≠ f i y) :
    Embedding H (KGraph.pi G) :=
  Embedding.intoPi f (by
    intro x y heq
    obtain ⟨i, hi⟩ := hcover x
    by_cases hy : Aux i y
    · exact hinj i x y hi hy (heq i)
    · exact (hdisj i x y hi hy (heq i)).elim)

end SingletonTransfer.KGraph
