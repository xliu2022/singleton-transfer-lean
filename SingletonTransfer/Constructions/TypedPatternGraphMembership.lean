module

public import SingletonTransfer.Constructions.TypedPatternGraph

/-! A literal edge witness in the finite typed-pattern graph. -/

@[expose] public section

namespace SingletonTransfer.TypedPattern

open Finset

universe u v

variable {Q : Type u} {P : Type v} [Fintype Q] [DecidableEq Q]
  [Fintype P] {H q k : ℕ}

theorem mem_graph_iff (hq : 0 < q) (b : P → ℕ) (type : ∀ p, Fin (b p) → Q)
    (hb : ∀ p, b p ≤ H) (G : ∀ p, KGraph k (Fin (b p))) (E : Finset (Vertex Q P H q)) :
    E ∈ (graph hq b type hb G).edges ↔
      ∃ e : Occurrence hq b type hb, ∃ S ∈ (G e.1).edges,
        S.image (occurrenceVertex b type e.1 e.2.1 e.2.2.val) = E := by
  classical
  simp only [graph, mem_biUnion, mem_univ, true_and, mem_image]

end SingletonTransfer.TypedPattern
