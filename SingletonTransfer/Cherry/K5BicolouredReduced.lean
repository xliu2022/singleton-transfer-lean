module

public import SingletonTransfer.Cherry.K5BicolouredFinite
public import SingletonTransfer.Cherry.K5PairColouring

/-! An actual reduced five-clique in every sufficiently large bicoloured reduced graph. -/

@[expose] public section

namespace SingletonTransfer.Cherry

universe u
attribute [local instance] Classical.propDecidable

theorem exists_bicoloured_reduced_five_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 5 ≤ N ∧ ∀ (I : Type u) [LinearOrder I] [Fintype I],
      N ≤ Fintype.card I → ∀ (R : ReducedGraph 3 I) (colour : ReducedColouring R),
      Bicoloured R colour → MonochromaticCompletionDense R colour (1/3+ε) →
      Nonempty (ReducedGraph.Embedding KGraph.cliqueFive R) := by
  obtain ⟨N, hN5, hN⟩ := PairSystem.exists_bicoloured_five_bound.{u,u} hε
  refine ⟨N, hN5, ?_⟩
  intro I instOrder instFinite hsize R colour hcolour hdegree
  obtain ⟨w⟩ := hN I R.PairSample hsize R.sampleWeight R.probability_sampleWeight
    R.pairSystem (R.pairColour colour) (ReducedGraph.bicoloured_pairSystem hcolour)
    (ReducedGraph.monochromaticCompletionDense_pairSystem hdegree)
  exact R.embedding_cliqueFive_of_pairSystemWitness w

end SingletonTransfer.Cherry
