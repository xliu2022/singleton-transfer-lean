module

public import SingletonTransfer.Cherry.K5GeneralReduced
public import SingletonTransfer.Density.CherryCompletionCriterion
public import SingletonTransfer.Cherry.TernarySeedDensity
public import SingletonTransfer.Constructions.CherrySeedTree

/-!
# The exact cherry density of the five-clique

The upper bound uses the proved uncoloured reduced forcing theorem and
the actual-host completion approximation.  The matching lower bound is
the explicit three-colour sum-one construction.
-/

@[expose] public section

namespace SingletonTransfer.CherrySeed

theorem cliqueFive_cherry_density_le_one_third :
    CherryDensity.density (fun _ : Unit => KGraph.cliqueFive) ≤ (1 / 3 : ℝ) := by
  apply CherryDensity.density_le_of_reduced_completion_forcing
    (fun _ : Unit => KGraph.cliqueFive) (fun _ => KGraph.cliqueFive_edges_nonempty)
    (by norm_num : (0 : ℝ) ≤ 1 / 3)
  intro ε hε
  obtain ⟨N, hN, hforcing⟩ := Cherry.exists_reduced_five_bound hε
  refine ⟨N, hN, ?_⟩
  intro R hR hfree
  exact hfree () (hforcing R hR)

theorem cliqueFive_cherry_density_eq_one_third :
    CherryDensity.density (fun _ : Unit => KGraph.cliqueFive) = (1 / 3 : ℝ) :=
  le_antisymm cliqueFive_cherry_density_le_one_third one_third_le_cliqueFive_cherry_density

theorem cliqueFive_directed_density_eq_one_third :
    DirectedDensity.density (fun _ : Unit => KGraph.cliqueFive.facePalette) = (1 / 3 : ℝ) := by
  rw [← cliqueFive_cherry_eq_directed]
  exact cliqueFive_cherry_density_eq_one_third

end SingletonTransfer.CherrySeed
