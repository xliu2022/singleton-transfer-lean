module

public import SingletonTransfer.Structure.SamplingKernelRelabel
public import SingletonTransfer.Structure.SamplingChangedLaws
public import SingletonTransfer.Density.OrdinaryLower

/-! # Actual hom-freeness and weighted density bounds with arbitrary finite labels -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.Hypergraphon

open MeasureTheory Sampling KGraph Filter Palette

universe u v w z
variable {k : ℕ} {Ω : Type u} [MeasurableSpace Ω]
variable {U : Type v} {V : Type w} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]

attribute [local instance] Classical.propDecidable

theorem ae_sampleGraph_ne_of_homDensity_zero (W : Hypergraphon k Ω) (Q : KGraph k V)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (hQ : W.homDensity μ Q = 0)
    (ν : V → Measure Ω) [∀ i, IsProbabilityMeasure (ν i)] (hν : ∀ i, ν i ≪ μ) :
    ∀ᵐ x ∂sampleMeasureWith ν, W.sampleGraph x ≠ Q := by
  have hzero := (integral_eq_zero_iff_of_nonneg (W.homIntegrand_nonneg Q)
    (W.integrable_homIntegrand Q μ)).mp hQ
  have hzero' := hzero.filter_mono (coordinateMeasureWith_absolutelyContinuous μ ν hν).ae_le
  have hint : (∫ x, W.homIntegrand Q x ∂coordinateMeasureWith ν) = 0 :=
    integral_eq_zero_of_ae hzero'
  have hmap : ∀ᵐ x ∂sampleMeasureWith ν, W.homMapIndicator Q (Function.Embedding.refl V) x = 0 := by
    apply (integral_eq_zero_iff_of_nonneg (fun x => (W.homMapIndicator_range Q _ x).1)
      (W.integrable_homMapIndicator_with Q _ ν)).mp
    rw [integral_homMapIndicator_refl_with, hint]
  filter_upwards [hmap] with x hx
  intro heq
  have hp : ∀ e ∈ Q.edges, e.image (Function.Embedding.refl V) ∈ (W.sampleGraph x).edges := by
    intro e he
    change e.image (fun v : V => v) ∈ (W.sampleGraph x).edges
    simpa [heq] using he
  rw [homMapIndicator_eq, ite_eq_left hp] at hx
  norm_num at hx

/-- Full hom-freeness for arbitrary finite source and sample label types. -/
theorem ae_sampleGraph_homFree_with (W : Hypergraphon k Ω) (H : KGraph k U)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (hH : W.homDensity μ H = 0)
    (ν : V → Measure Ω) [∀ i, IsProbabilityMeasure (ν i)] (hν : ∀ i, ν i ≪ μ) :
    ∀ᵐ x ∂sampleMeasureWith ν, (W.sampleGraph x).HomFree H := by
  have hQ (Q : KGraph k V) : ∀ᵐ x ∂sampleMeasureWith ν,
      Nonempty (KGraph.Hom H Q) → W.sampleGraph x ≠ Q := by
    by_cases h : Nonempty (KGraph.Hom H Q)
    · obtain ⟨f⟩ := h
      exact (W.ae_sampleGraph_ne_of_homDensity_zero Q μ
        (W.homDensity_zero_of_graphHom f μ hH) ν hν).mono (fun _ h _ => h)
    · exact Filter.Eventually.of_forall (fun _ hf => (h hf).elim)
  filter_upwards [ae_all_iff.mpr hQ] with x hx
  intro h
  exact hx (W.sampleGraph x) h rfl

theorem ae_sampleGraph_homFreeFamily_with {ι : Type v} {C : ι → Type z} [Countable ι]
    [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]
    (W : Hypergraphon k Ω) (F : ∀ i, KGraph k (C i))
    (μ : Measure Ω) [IsProbabilityMeasure μ] (hF : ∀ i, W.homDensity μ (F i) = 0)
    (ν : V → Measure Ω) [∀ i, IsProbabilityMeasure (ν i)] (hν : ∀ i, ν i ≪ μ) :
    ∀ᵐ x ∂sampleMeasureWith ν, HomFreeFamily F (W.sampleGraph x) :=
  ae_all_iff.mpr (fun i => W.ae_sampleGraph_homFree_with (F i) μ (hF i) ν hν)

/-- Every actual weighted sample obeys the ordinary Turán upper bound almost surely. -/
theorem ae_weightedValue_sample_le_density {ι : Type v} {C : ι → Type z} [Countable ι]
    [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]
    (W : Hypergraphon k Ω) (F : ∀ i, KGraph k (C i)) (hFedge : ∀ i, (F i).edges.Nonempty)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (hF : ∀ i, W.homDensity μ (F i) = 0)
    (ν : V → Measure Ω) [∀ i, IsProbabilityMeasure (ν i)] (hν : ∀ i, ν i ≪ μ)
    (weights : V → ℝ) (hw : IsProbabilityWeight weights) :
    ∀ᵐ x ∂sampleMeasureWith ν,
      weightedValue (W.sampleGraph x).toPalette weights ≤ OrdinaryDensity.density F := by
  filter_upwards [W.ae_sampleGraph_homFreeFamily_with F μ hF ν hν] with x hx
  exact (weightedValue_le_lagrangian _ hw).trans
    (OrdinaryDensity.lagrangian_le_density_of_homFree hFedge (W.sampleGraph x) hx)

end SingletonTransfer.Structure.Hypergraphon
