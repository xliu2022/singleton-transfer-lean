module

public import SingletonTransfer.Structure.F5TripartiteTemplate
public import SingletonTransfer.Structure.StationarityNearMax

/-!
# The unique balanced maximum of the complete tripartite polynomial

The finite relation is the actual three-vertex single-edge graph. Its value
is `6abc`; equality at `2/9` forces all three class proportions to be `1/3`.
Compactness then gives convergence of the proportions for near-maxima.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure

open KGraph Palette Filter
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

theorem weightedValue_edgeGraph (k : ℕ) (w : Fin k → ℝ) :
    weightedValue (edgeGraph k).toPalette w = (k.factorial : ℝ) * ∏ i, w i := by
  unfold weightedValue
  calc
    _ = ∑ _t ∈ (edgeGraph k).toPalette.tuples, ∏ i, w i := by
      apply Finset.sum_congr rfl
      intro t ht
      exact ((edgeGraph k).toPalette_rainbow t ht).bijective_of_finite.prod_comp w
    _ = _ := by
      simp only [Finset.sum_const, nsmul_eq_mul, card_toPalette, edgeGraph,
        Finset.card_singleton, mul_one]

theorem tripartite_weight_eq_of_max (w : Fin 3 → ℝ)
    (hw : IsProbabilityWeight w)
    (he : weightedValue (edgeGraph 3).toPalette w = (2 / 9 : ℝ)) :
    ∀ i, w i = (1 / 3 : ℝ) := by
  have hs : w 0 + w 1 + w 2 = 1 := by
    simpa [Fin.sum_univ_succ, add_assoc] using hw.2
  have hp : w 0 * w 1 * w 2 = (1 / 27 : ℝ) := by
    rw [weightedValue_edgeGraph] at he
    norm_num [Fin.prod_univ_succ] at he
    nlinarith
  have hbc : w 1 + w 2 = 1 - w 0 := by linarith
  have hprod : 4 * w 0 * w 1 * w 2 ≤ w 0 * (w 1 + w 2)^2 := by
    nlinarith [mul_nonneg (hw.1 0) (sq_nonneg (w 1 - w 2))]
  rw [hbc] at hprod
  have hfactor : (w 0 - 1 / 3)^2 * (4 / 3 - w 0) ≤ 0 := by nlinarith
  have hcpos : 0 < (4 / 3 : ℝ) - w 0 := by linarith [hw.le_one 0]
  have hs0 : (w 0 - 1 / 3)^2 = 0 := le_antisymm
    (nonpos_of_mul_nonpos_left hfactor hcpos) (sq_nonneg _)
  have h0 : w 0 = 1 / 3 := sub_eq_zero.mp (sq_eq_zero_iff.mp hs0)
  rw [h0] at hp hs
  have hp12 : w 1 * w 2 = 1 / 9 := by nlinarith
  have hs12 : w 1 + w 2 = 2 / 3 := by linarith
  have hs1 : (w 1 - 1 / 3)^2 = 0 := by
    have hm := congrArg (fun z : ℝ => w 1 * z) hs12
    nlinarith
  have h1 : w 1 = 1 / 3 := sub_eq_zero.mp (sq_eq_zero_iff.mp hs1)
  have h2 : w 2 = 1 / 3 := by linarith
  intro i
  fin_cases i <;> assumption

/-- Any sequence of actual tripartite class weights whose densities tend
to `2/9` becomes balanced. Zero class weights are allowed in the input. -/
theorem tendsto_tripartite_weights_of_near_max (w : ℕ → Fin 3 → ℝ)
    (hw : ∀ j, IsProbabilityWeight (w j))
    (hvalue : Tendsto (fun j => weightedValue (edgeGraph 3).toPalette (w j))
      atTop (𝓝 (2 / 9 : ℝ))) (i : Fin 3) :
    Tendsto (fun j => w j i) atTop (𝓝 (1 / 3 : ℝ)) := by
  apply Stationarity.tendsto_of_compact_level isCompact_probabilityWeights
    (weightedValue (edgeGraph 3).toPalette) (fun z : Fin 3 → ℝ => z i)
    (continuous_weightedValue _) (continuous_apply i)
    (fun z hz he => tripartite_weight_eq_of_max z hz he i) hw hvalue

end SingletonTransfer.Structure
