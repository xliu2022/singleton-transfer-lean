module

public import SingletonTransfer.Density.Codegree
public import SingletonTransfer.Constructions.DirectExamples
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

/-! The one-edge forbidden graph has codegree threshold zero. -/

@[expose] public section

namespace SingletonTransfer.Direct

open ThreeGraph CodegreeDensity

universe u
variable {V : Type u} [DecidableEq V]

/-- Every actual edge is an injective copy of the one-edge three-graph. -/
def singleEdgeEmbedding {G : ThreeGraph V} {x y z : V} (h : G.Edge x y z) :
    Embedding singleEdge G where
  toFun := ![x,y,z]
  injective := by
    intro i j hij
    have hd := edge_distinct h
    fin_cases i <;> fin_cases j <;> simp_all
  map_edge := by
    intro i j k he
    have hd := edge_distinct he
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all

theorem singleEdge_edges_nonempty : singleEdge.edges.Nonempty := by
  simp [singleEdge]

/-- Positive normalized minimum codegree forces a triple once two vertices exist. -/
theorem singleEdge_eventually_embeds {d : ℝ} (hd : 0 < d) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ G : ThreeGraph (Fin n),
      G.HasMinCodegree (d * n) → Nonempty (Embedding singleEdge G) := by
  refine ⟨2, ?_⟩
  intro n hn G hG
  let x : Fin n := ⟨0, by omega⟩
  let y : Fin n := ⟨1, by omega⟩
  have hxy : x ≠ y := by intro h; have := congrArg Fin.val h; simp [x,y] at this
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hdegree : (0 : ℝ) < G.codegree x y :=
    (mul_pos hd hnpos).trans_le (hG x y hxy)
  have hcard : 0 < (G.neighbors x y).card := by
    exact_mod_cast hdegree
  obtain ⟨z, hz⟩ := Finset.card_pos.mp hcard
  exact ⟨singleEdgeEmbedding ((mem_neighbors G x y z).mp hz)⟩

theorem singleEdge_density : density singleEdge = 0 := by
  apply le_antisymm _ (density_nonneg singleEdge_edges_nonempty)
  apply le_of_forall_gt_imp_ge_of_dense
  intro d hd
  exact density_le_of_eventually_embeds singleEdge_edges_nonempty
    (singleEdge_eventually_embeds hd)

end SingletonTransfer.Direct
