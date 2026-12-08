module

public import SingletonTransfer.Structure.NearCompleteSeedForbidden
public import SingletonTransfer.Structure.MultiColorabilityKernel
public import SingletonTransfer.Structure.PairCoveredTemplateStability

/-!
# Actual finite forbidden families of every positive finite stability number

The explicit near-complete templates have a common optimum, unique uniform
optimizing weights, pair-covered support, and distinct genuine profiles.
The proved classification of all actual extremal kernels supplies the upper
bound through finite edit recovery.  The actual separated finite realization
sequences give the matching lower bound.  No classification, representation,
or stability premise remains in the final equality.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Structure.NearCompleteSeeds

open KGraph Palette MeasureTheory
open scoped unitInterval

attribute [local irreducible] chosenLength chosenOrder

/-- Every actual extremal kernel for the constructed forbidden family has
the full homomorphism profile of one of the explicit uniform templates. -/
theorem homProfile_eq_templateFamily (t : ℕ) (ht : 0 < t)
    {Ω : Type*} [MeasurableSpace Ω] (W : Hypergraphon 3 Ω)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hF : ∀ i, W.homDensity μ (forbiddenFamily t i) = 0)
    (hext : W.edgeDensity μ = OrdinaryDensity.density (forbiddenFamily t)) :
    ∃ i, W.homProfile μ = (templateFamily t i).profile := by
  let : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
  obtain ⟨i, hi⟩ := W.homProfile_eq_template_of_multiColorability
    (graphFamily t) (by have h := chosenOrder_ge t; omega) (commonDensity t)
    (graphFamily_lagrangian t) (graphFamily_uniformValue t)
    (graphFamily_unique_optimum t) (graphFamily_pairCovered t)
    (fun i j => (graphFamily_edges_card t i).trans (graphFamily_edges_card t j).symm)
    μ hF hext
  exact ⟨i, hi⟩

/-- The actual canonical realizations form a stable comparison list.
The conclusion is ordinary edit stability, not merely profile convergence. -/
theorem stableRelativeTo_forbiddenFamily (t : ℕ) (ht : 0 < t) :
    StableRelativeTo (forbiddenFamily t) (templateFamily t) := by
  apply stableRelativeTo_of_pairCovered_kernel_classification
    (forbiddenFamily t) (by decide) ht (templateFamily t) (graphFamily t)
    (fun _ => rfl) (graphFamily_pairCovered t)
  intro W hF hext
  exact homProfile_eq_templateFamily t ht W (volume : Measure I) hF hext

theorem stableWith_forbiddenFamily (t : ℕ) (ht : 0 < t) :
    StableWith (forbiddenFamily t) t :=
  (stableRelativeTo_forbiddenFamily t ht).stableWith

/-- Every positive natural number is the actual ordinary stability number
of the explicitly constructed nonempty finite forbidden family. -/
theorem stabilityNumber_forbiddenFamily (t : ℕ) (ht : 0 < t) :
    stabilityNumber (forbiddenFamily t) = (t : ℕ∞) :=
  le_antisymm (stabilityNumber_le_of_stableWith (stableWith_forbiddenFamily t ht))
    (le_stabilityNumber_forbiddenFamily t ht)

end SingletonTransfer.Structure.NearCompleteSeeds
