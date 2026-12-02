module

public import SingletonTransfer.Cherry.K5BicolouredForcing
public import SingletonTransfer.Cherry.K5PairReindex

/-! The bicoloured five-clique bound for arbitrary finite index sets. -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Cherry.PairSystem

open Palette

universe u v

theorem exists_bicoloured_five_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 5 ≤ N ∧ ∀ (I : Type u) [Fintype I] (X : Type v) [Fintype X],
      N ≤ Fintype.card I → ∀ (μ : X → ℝ), IsProbabilityWeight μ →
      ∀ (A : PairSystem I X) (colour : Colouring I X),
      A.Bicoloured μ colour → A.MonochromaticCompletionDense μ colour (1/3+ε) →
      Nonempty A.FiveWitness := by
  obtain ⟨N, hN⟩ := exists_bicoloured_five_forcing.{v} hε
  refine ⟨max N 5, le_max_right _ _, ?_⟩
  intro I instI X instX hsize μ hμ A colour hcolour hdegree
  let f : Fin N ↪ I :=
    (Fin.castLEEmb ((le_max_left N 5).trans hsize)).trans (Fintype.equivFin I).symm.toEmbedding
  obtain ⟨w⟩ := hN X μ hμ (A.reindex f) (reindexColour colour f)
    (hcolour.reindex f) (hdegree.reindex f)
  exact ⟨w.mapIndex f⟩

end SingletonTransfer.Cherry.PairSystem
