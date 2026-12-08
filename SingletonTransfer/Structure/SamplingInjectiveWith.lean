module

public import SingletonTransfer.Structure.SamplingChangedLaws

/-! # Exact prescribed-copy probabilities under independent conditional laws -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.Hypergraphon

open MeasureTheory

universe u v w
variable {k : ℕ} {Ω : Type u} [MeasurableSpace Ω]
variable {U : Type v} {V : Type w}
  [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]

/-- Every proper-face coordinate and every edge coin of an injectively
selected block has the correct law, even when the other labels have different laws. -/
theorem integral_homMapIndicator_injective_with (W : Hypergraphon k Ω)
    (A : KGraph k U) (f : U ↪ V) (ν : V → Measure Ω)
    [∀ i, IsProbabilityMeasure (ν i)] :
    (∫ x, W.homMapIndicator A f x ∂sampleMeasureWith ν) =
      ∫ x, W.homIntegrand A x ∂coordinateMeasureWith (fun i => ν (f i)) := by
  rw [sampleMeasureWith, integral_prod _ (W.integrable_homMapIndicator_with A f ν)]
  simp_rw [integral_homMapIndicator_coins]
  exact integral_restrict_with ν f (W.measurable_homIntegrand A)

/-- A block of labels with one common law has exactly its actual kernel
homomorphism density as the prescribed-copy probability. -/
theorem integral_homMapIndicator_injective_const_law (W : Hypergraphon k Ω)
    (A : KGraph k U) (f : U ↪ V) (ν : V → Measure Ω)
    [∀ i, IsProbabilityMeasure (ν i)] (ξ : Measure Ω) (hlaw : ∀ i, ν (f i) = ξ) :
    (∫ x, W.homMapIndicator A f x ∂sampleMeasureWith ν) = W.homDensity ξ A := by
  rw [W.integral_homMapIndicator_injective_with A f ν]
  simp_rw [hlaw]
  rfl

end SingletonTransfer.Structure.Hypergraphon
