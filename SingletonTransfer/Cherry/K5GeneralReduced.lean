module

public import SingletonTransfer.Cherry.K5GeneralForcing
public import SingletonTransfer.Cherry.K5PairDensity

/-! Actual reduced five-cliques from ordinary completion density. -/

@[expose] public section

namespace SingletonTransfer.Cherry

universe u
attribute [local instance] Classical.propDecidable

theorem exists_reduced_five_finite_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 5 ≤ N ∧ ∀ (I : Type u) [LinearOrder I] [Fintype I],
      N ≤ Fintype.card I → ∀ R : ReducedGraph 3 I,
        R.CompletionDense (1 / 3 + ε) →
        Nonempty (ReducedGraph.Embedding KGraph.cliqueFive R) := by
  obtain ⟨N, hN5, hN⟩ := PairSystem.exists_general_five_bound.{u,u} hε
  refine ⟨N, hN5, ?_⟩
  intro I instOrder instFinite hI R hdense
  obtain ⟨w⟩ := hN I R.PairSample hI R.sampleWeight R.probability_sampleWeight
    R.pairSystem hdense.pairSystem
  exact R.embedding_cliqueFive_of_pairSystemWitness w

/-- The fixed finite-index interface for the host extraction theorem. -/
theorem exists_reduced_five_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 3 ≤ N ∧ ∀ R : ReducedGraph 3 (Fin N),
      R.CompletionDense (1 / 3 + ε) →
      Nonempty (ReducedGraph.Embedding KGraph.cliqueFive R) := by
  obtain ⟨N, hN, hforce⟩ := exists_reduced_five_finite_bound.{0} hε
  exact ⟨N, by omega, hforce (Fin N) (by simp)⟩

end SingletonTransfer.Cherry
