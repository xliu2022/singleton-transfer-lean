module

public import SingletonTransfer.Constructions.RootDistinctMass
public import SingletonTransfer.Palette.Lagrangian
public import SingletonTransfer.Structure.FiniteTemplates
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic

/-!
# The explicit six-vertex seed with a continuum of optimal weightings

The eight actual edges are `135,136,145,146,234,236,245,256` in
one-based notation. Its normalized Lagrangian is exactly `2/9`. The proof
expands the actual edge polynomial and bounds two bipartite products; no
external extremal result is assumed.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.GammaSeed

open KGraph Palette
open scoped BigOperators

/-- The actual six-vertex, eight-edge triple system, numbered from zero. -/
def graph : KGraph 3 (Fin 6) where
  edges := {{0, 2, 4}, {0, 2, 5}, {0, 3, 4}, {0, 3, 5},
    {1, 2, 3}, {1, 2, 5}, {1, 3, 4}, {1, 4, 5}}
  uniform := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem graph_edges_nonempty : graph.edges.Nonempty := by decide

theorem graph_edges_card : graph.edges.card = 8 := by decide

/-- The actual normalized edge polynomial, including its factor `3!`. -/
theorem weightedValue_graph (x : Fin 6 → ℝ) :
    weightedValue graph.toPalette x =
      6 * (x 0 * (x 2 + x 3) * (x 4 + x 5) +
        x 1 * (x 2 + x 4) * (x 3 + x 5)) := by
  rw [weightedValue_toPalette]
  simp (disch := decide) only [graph, Finset.sum_insert, Finset.sum_singleton,
    Finset.prod_insert, Finset.prod_singleton]
  norm_num
  ring

/-- Every actual probability weighting has normalized value at most `2/9`. -/
theorem weightedValue_graph_le (x : Fin 6 → ℝ) (hx : IsProbabilityWeight x) :
    weightedValue graph.toPalette x ≤ (2 / 9 : ℝ) := by
  have hm : x 0 + x 1 + x 2 + x 3 + x 4 + x 5 = 1 := by
    simpa [Fin.sum_univ_succ, add_assoc] using hx.2
  let s := x 0 + x 1
  let c := x 2 + x 3 + x 4 + x 5
  have hc0 : 0 ≤ c := add_nonneg (add_nonneg (add_nonneg (hx.1 2) (hx.1 3))
    (hx.1 4)) (hx.1 5)
  have hsc : s + c = 1 := by dsimp [s, c]; linarith only [hm]
  have hs1 : s ≤ 1 := by linarith only [hc0, hsc]
  have hp : (x 2 + x 3) * (x 4 + x 5) ≤ c ^ 2 / 4 := by
    dsimp [c]
    nlinarith only [sq_nonneg (x 2 + x 3 - x 4 - x 5)]
  have hq : (x 2 + x 4) * (x 3 + x 5) ≤ c ^ 2 / 4 := by
    dsimp [c]
    nlinarith only [sq_nonneg (x 2 + x 4 - x 3 - x 5)]
  have hp' := mul_le_mul_of_nonneg_left hp (hx.1 0)
  have hq' := mul_le_mul_of_nonneg_left hq (hx.1 1)
  have hbound : weightedValue graph.toPalette x ≤ (3 / 2 : ℝ) * s * c ^ 2 := by
    rw [weightedValue_graph]
    dsimp only [s]
    nlinarith only [hp', hq']
  have hc : c = 1 - s := by linarith only [hsc]
  rw [hc] at hbound
  have hlast : (3 / 2 : ℝ) * s * (1 - s) ^ 2 ≤ 2 / 9 := by
    have hpositive := mul_nonneg (sq_nonneg (s - 1 / 3))
      (show 0 ≤ (4 / 3 : ℝ) - s by linarith only [hs1])
    nlinarith only [hpositive]
  exact hbound.trans hlast

/-- The actual one-parameter family of vertex probability weights. -/
def weight (u : ℝ) : Fin 6 → ℝ := ![1/6, 1/6, u, 1/3-u, 1/3-u, u]

theorem sum_weight (u : ℝ) : ∑ i, weight u i = 1 := by
  simp [weight, Fin.sum_univ_succ]
  ring

theorem weight_positive {u : ℝ} (hu : 0 < u) (hu' : u < 1 / 6) :
    ∀ i, 0 < weight u i := by
  intro i
  fin_cases i <;> dsimp [weight] <;> linarith

theorem weight_probability {u : ℝ} (hu : 0 < u) (hu' : u < 1 / 6) :
    IsProbabilityWeight (weight u) :=
  ⟨fun i => (weight_positive hu hu' i).le, sum_weight u⟩

theorem weightedValue_weight (u : ℝ) :
    weightedValue graph.toPalette (weight u) = (2 / 9 : ℝ) := by
  rw [weightedValue_graph]
  dsimp [weight]
  ring

/-- The optimum of this actual finite graph is exactly the claimed seed
density, proved by the polynomial upper bound and a concrete positive weighting. -/
theorem lagrangian_graph : lagrangian graph.toPalette = (2 / 9 : ℝ) := by
  apply le_antisymm (lagrangian_le _ (by norm_num) weightedValue_graph_le)
  rw [← weightedValue_weight (1 / 12)]
  exact weightedValue_le_lagrangian _ (weight_probability (by norm_num) (by norm_num))

/-- A genuine positive finite weighted template at each parameter value. -/
def template (u : ℝ) (hu : 0 < u) (hu' : u < 1 / 6) : FiniteWeightedTemplate 3 where
  classCount := 6
  palette := graph.toPalette
  symmetric := graph.toPalette_symmetric
  weight := weight u
  positive := weight_positive hu hu'
  sum_one := sum_weight u

end SingletonTransfer.Structure.GammaSeed
