module

public import SingletonTransfer.Structure.SamplingHomFreeWith

/-! # The kernel density bound for forbidden graphs on arbitrary finite types -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.Hypergraphon

open MeasureTheory Sampling Filter KGraph WeightedKernel
open scoped Topology

universe u v w
variable {k : ℕ} {Ω : Type u} [MeasurableSpace Ω]
variable {ι : Type v} {C : ι → Type w} [Countable ι]
  [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]

/-- The actual finite weighted sampling bound and the one-edge first moment
give the ordinary Turán bound without relabelling the forbidden family. -/
theorem edgeDensity_le_ordinaryDensity_general (W : Hypergraphon k Ω)
    (F : ∀ i, KGraph k (C i)) (hFedge : ∀ i, (F i).edges.Nonempty)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hF : ∀ i, W.homDensity μ (F i) = 0) : W.edgeDensity μ ≤ OrdinaryDensity.density F := by
  have hlim := W.tendsto_integral_finiteHomDensity_sample (edgeTest k) μ id tendsto_id
  change Tendsto _ atTop (𝓝 (W.homDensity μ (edgeGraph k))) at hlim
  rw [homDensity_edgeGraph] at hlim
  apply le_of_tendsto_of_tendsto hlim tendsto_const_nhds
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hbound := W.ae_weightedValue_sample_le_density F hFedge μ hF
    (fun _ : Fin n => μ) (fun _ => Measure.AbsolutelyContinuous.rfl)
    (uniformFinWeight n) (isProbabilityWeight_uniformFinWeight (by omega))
  have hb : ∀ᵐ x : SampleSpace k (Fin n) Ω ∂sampleMeasure μ,
      finiteHomDensity (edgeTest k) (W.sampleGraph x) ≤ OrdinaryDensity.density F := by
    rw [sampleMeasureWith_const] at hbound
    filter_upwards [hbound] with x hx
    rw [finiteHomDensity_edgeTest, uniformValue, Fintype.card_fin]
    exact hx
  change (∫ x : SampleSpace k (Fin n) Ω,
    finiteHomDensity (edgeTest k) (W.sampleGraph x) ∂sampleMeasure μ) ≤ OrdinaryDensity.density F
  simpa only [integral_const, probReal_univ, one_smul] using
    integral_mono_ae (W.integrable_finiteHomDensity_sample (edgeTest k) μ)
      (integrable_const (OrdinaryDensity.density F)) hb

end SingletonTransfer.Structure.Hypergraphon
