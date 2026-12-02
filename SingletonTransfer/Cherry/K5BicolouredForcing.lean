module

public import SingletonTransfer.Cherry.K5ConditionedModel
public import SingletonTransfer.Cherry.K5DegreeNumerics
public import SingletonTransfer.Cherry.K5ColourBalance
public import SingletonTransfer.Cherry.K5PairFractions

/-!
# Bicoloured reduced incidence systems of monochromatic degree above one third

The index bound is chosen before the alphabet and all probability weights.
The output is an actual ten-edge five-vertex witness.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Cherry.PairSystem

open K5Averaging Palette WeightedKernel

universe v
attribute [local instance] Classical.propDecidable

theorem exists_bicoloured_five_forcing {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (X : Type v) [Fintype X] (μ : X → ℝ),
      IsProbabilityWeight μ → ∀ (A : PairSystem (Fin N) X) (colour : Colouring (Fin N) X),
      A.Bicoloured μ colour → A.MonochromaticCompletionDense μ colour (1/3+ε) →
      Nonempty A.FiveWitness := by
  obtain ⟨N, hN⟩ := exists_pair_colour_upper_bounds 5 (by decide) hε
  refine ⟨N, ?_⟩
  intro X inst μ hμ A colour hcolour hdegree
  obtain ⟨f, blue, red, c, hbluepos, horder, hgap, hclasses⟩ :=
    hN (pairFraction μ colour) (pairFraction_mem hμ colour)
  have hpair (i j : Fin 5) (hij : i ≠ j) :
      event μ (fun x => colour (f i) (f j) x = c) ≤ blue ∧
      event μ (fun x => colour (f i) (f j) x = !c) ≤ red := by
    let p : Face 2 (Fin 5) := ⟨{i,j}, by simp only [Finset.card_pair hij]⟩
    have hp : (Face.map f.toEmbedding p).val = {f i,f j} := by
      simp only [Face.map_val, p, Finset.map_insert, Finset.map_singleton]
      rfl
    rw [pairFraction_colour hμ hcolour.1 (Face.map f.toEmbedding p) (f i) (f j) hp c,
      pairFraction_opposite hμ hcolour.1 (Face.map f.toEmbedding p) (f i) (f j) hp c]
    exact hclasses p
  have hd : 0 < (1 : ℝ)/3+ε := by linarith
  have hdeg := A.conditionedModel_degrees μ hμ colour hcolour f.toEmbedding c hd.le hdegree
    (fun i j hij => (hpair i j hij).1) (fun i j hij => (hpair i j hij).2)
  apply A.fiveWitness_of_conditionedModel μ hμ colour hcolour f.toEmbedding c
  exact (A.conditionedModel μ hμ colour hcolour f.toEmbedding c).exists_witness_of_colour_upper_bounds
    hbluepos horder hd (by linarith only [hgap]) hdeg

end SingletonTransfer.Cherry.PairSystem
