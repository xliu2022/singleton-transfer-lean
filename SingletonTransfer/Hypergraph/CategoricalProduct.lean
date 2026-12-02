module

public import SingletonTransfer.Palette.Product
public import SingletonTransfer.Constructions.FamilyJoinPartition

/-! # Actual categorical products of simple uniform hypergraphs -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.KGraph

universe u v

section Tuples

variable {V : Type u} [DecidableEq V] {k : ℕ}

theorem tupleEdge_cons (x : V) (t : Fin k → V) :
    tupleEdge (Fin.cons x t) = insert x (tupleEdge t) := by
  ext y
  simp [mem_tupleEdge, Fin.exists_fin_succ, eq_comm]

end Tuples

variable {ι : Type u} {V : ι → Type v} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] {k : ℕ}

def pi (G : ∀ i, KGraph k (V i)) : KGraph k (∀ i, V i) :=
  (Palette.pi (fun i => (G i).toPalette)).toKGraph
    (Palette.rainbow_pi_of_factor _ (Classical.choice ‹Nonempty ι›)
      (G (Classical.choice ‹Nonempty ι›)).toPalette_rainbow)

theorem pi_toPalette (G : ∀ i, KGraph k (V i)) :
    (pi G).toPalette = Palette.pi (fun i => (G i).toPalette) :=
  Palette.toKGraph_toPalette _ (Palette.symmetric_pi _ (fun i => (G i).toPalette_symmetric))

@[simp] theorem mem_tupleEdge_pi (G : ∀ i, KGraph k (V i)) (t : Fin k → ∀ i, V i) :
    tupleEdge t ∈ (pi G).edges ↔ ∀ i, tupleEdge (fun j => t j i) ∈ (G i).edges := by
  rw [← mem_toPalette, pi_toPalette, Palette.mem_pi]
  simp only [mem_toPalette]

def piProjection (G : ∀ i, KGraph k (V i)) (i : ι) : Hom (pi G) (G i) :=
  Hom.ofPalette (by
    rw [pi_toPalette]
    exact Palette.evalHom (fun i => (G i).toPalette) i)

end SingletonTransfer.KGraph
