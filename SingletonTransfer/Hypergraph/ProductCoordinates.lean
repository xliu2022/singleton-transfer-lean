module

public import SingletonTransfer.Hypergraph.CategoricalProduct

/-! # Literal coordinate maps for categorical products -/

@[expose] public section

namespace SingletonTransfer.KGraph

universe u v

variable {I : Type u} {V : I → Type v} [Fintype I] [DecidableEq I] [Nonempty I]
  [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] {k : ℕ}

def coordinateHom (G : ∀ i, KGraph k (V i)) (i : I) : Hom (pi G) (G i) where
  toFun x := x i
  map_edge := by
    intro E hE
    let t := enumerate E ((pi G).uniform E hE)
    have ht : tupleEdge t = E := tupleEdge_enumerate E ((pi G).uniform E hE)
    have hcoord := (mem_tupleEdge_pi G t).mp (ht.symm ▸ hE) i
    have he : tupleEdge (fun j => t j i) = E.image (fun x => x i) := by
      rw [← ht, ← tupleEdge_comp]
      rfl
    exact he ▸ hcoord

@[simp] theorem coordinateHom_apply (G : ∀ i, KGraph k (V i)) (i : I) (x : ∀ i, V i) :
    coordinateHom G i x = x i := rfl

theorem mem_pi_edges_iff (G : ∀ i, KGraph k (V i)) (E : Finset (∀ i, V i)) :
    E ∈ (pi G).edges ↔ E.card = k ∧ ∀ i, E.image (fun x => x i) ∈ (G i).edges := by
  constructor
  · intro hE
    exact ⟨(pi G).uniform E hE, fun i => (coordinateHom G i).map_edge E hE⟩
  · rintro ⟨hcard, hE⟩
    let t := enumerate E hcard
    have ht : tupleEdge t = E := tupleEdge_enumerate E hcard
    rw [← ht, mem_tupleEdge_pi]
    intro i
    have he : tupleEdge (fun j => t j i) = E.image (fun x => x i) := by
      rw [← ht, ← tupleEdge_comp]
      rfl
    rw [he]
    exact hE i

end SingletonTransfer.KGraph
