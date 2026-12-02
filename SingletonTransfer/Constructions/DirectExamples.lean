module

public import SingletonTransfer.Constructions.DirectCounts
public import Mathlib.Tactic.NormNum

/-!
# Small exact examples of the direct construction

These statements count the vertices and actual edge sets of the constructed
hypergraphs. They do not assume a numerical codegree-density theorem.
-/

@[expose] public section

namespace SingletonTransfer.Direct

/-- One triple on three vertices. -/
def singleEdge : ThreeGraph (Fin 3) where
  edges := {{0,1,2}}
  uniform := by
    intro e he
    simp only [Finset.mem_singleton] at he
    subst e
    decide

/-- `F_{3,2}` in zero-based vertex notation. -/
def f32 : ThreeGraph (Fin 5) where
  edges := {{0,1,2},{0,1,3},{0,1,4},{2,3,4}}
  uniform := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;> decide

theorem singleEdge_vertices : Fintype.card (Vertex (Fin 3) 1) = 33 := by
  rw [show 1 = 0 + 1 by rfl, vertex_card_succ]
  norm_num [vertex_card_zero]

theorem f32_vertices : Fintype.card (Vertex (Fin 5) 1) = 135 := by
  rw [show 1 = 0 + 1 by rfl, vertex_card_succ]
  norm_num [vertex_card_zero]

/-- The actual edge set of `D₁` of one triple has 38 edges. -/
theorem singleEdge_edges : (graph singleEdge 1).edges.card = 38 := by
  rw [show 1 = 0 + 1 by rfl, graph_edges_card_succ]
  norm_num [graph_zero, singleEdge, Vertex]
  decide

/-- The actual edge set of `D₁(F₃,₂)` has 233 edges. -/
theorem f32_edges : (graph f32 1).edges.card = 233 := by
  rw [show 1 = 0 + 1 by rfl, graph_edges_card_succ]
  norm_num [graph_zero, f32, Vertex]
  decide

end SingletonTransfer.Direct
