module

public import SingletonTransfer.Structure.SamplingHomPositivity
public import SingletonTransfer.Structure.SamplingFreeKernel
public import SingletonTransfer.Structure.SamplingAbsoluteContinuity

/-!
# Almost-sure hom-freeness and changes of sampling laws

Kernel positivity transfer upgrades zero forbidden homomorphism densities
to genuine almost-sure hom-freeness of every finite sample. This remains true
when the vertex laws are independently changed to absolutely continuous laws.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Structure.Hypergraphon

open MeasureTheory Sampling Filter KGraph
open scoped ENNReal unitInterval

universe u v
variable {k n : ℕ} {Ω : Type u} [MeasurableSpace Ω]

/-- Zero forbidden density excludes every homomorphism almost surely,
including maps identifying vertices outside a common edge. -/
theorem ae_sampleGraph_homFree (W : Hypergraphon k Ω) (A : FiniteGraph k)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (hA : W.homDensity μ A.2 = 0) :
    ∀ᵐ x : SampleSpace k (Fin n) Ω ∂sampleMeasure μ, (W.sampleGraph x).HomFree A.2 := by
  classical
  have hG (G : KGraph k (Fin n)) :
      ∀ᵐ x : SampleSpace k (Fin n) Ω ∂sampleMeasure μ,
        Nonempty (Hom A.2 G) → (W.sampleGraph x).Free G := by
    by_cases h : Nonempty (Hom A.2 G)
    · obtain ⟨f⟩ := h
      have hz := W.homDensity_eq_zero_of_hom A ⟨n, G⟩ f μ hA
      exact (W.ae_sampleGraph_free ⟨n, G⟩ μ hz).mono (fun _ hx _ => hx)
    · exact Filter.Eventually.of_forall (fun _ h' => (h h').elim)
  filter_upwards [ae_all_iff.mpr hG] with x hx
  intro h
  exact hx (W.sampleGraph x) h ⟨Embedding.refl (W.sampleGraph x)⟩

theorem ae_sampleGraph_homFreeFamily {ι : Type v} [Countable ι]
    (W : Hypergraphon k Ω) (F : ι → FiniteGraph k)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (hF : ∀ i, W.homDensity μ (F i).2 = 0) :
    ∀ᵐ x : SampleSpace k (Fin n) Ω ∂sampleMeasure μ,
      HomFreeFamily (fun i => (F i).2) (W.sampleGraph x) :=
  ae_all_iff.mpr (fun i => W.ae_sampleGraph_homFree (F i) μ (hF i))

/-- The genuine sampling law with one possibly different law per vertex;
proper-face coordinates and fresh edge coins retain their uniform laws. -/
def changedSampleMeasure (ν : Fin n → Measure Ω) : Measure (SampleSpace k (Fin n) Ω) :=
  ((Measure.pi ν).prod
    (Measure.pi (fun _ : AuxFace k (Fin n) => (volume : Measure I)))).prod
      (Measure.pi (fun _ : EdgeSet k (Fin n) => (volume : Measure I)))

instance changedSampleMeasure_probability (ν : Fin n → Measure Ω)
    [∀ i, IsProbabilityMeasure (ν i)] :
    IsProbabilityMeasure (changedSampleMeasure (k := k) ν) := by
  unfold changedSampleMeasure
  infer_instance

theorem changedSampleMeasure_absolutelyContinuous (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : Fin n → Measure Ω) [∀ i, IsProbabilityMeasure (ν i)] (hν : ∀ i, ν i ≪ μ) :
    changedSampleMeasure (k := k) ν ≪ sampleMeasure μ := by
  exact ((absolutelyContinuous_pi ν (fun _ => μ) hν).prod
    (Measure.AbsolutelyContinuous.refl _)).prod (Measure.AbsolutelyContinuous.refl _)

/-- Lemma 2.1 remains valid for arbitrary independent vertex restrictions
whose laws are absolutely continuous with respect to the original law. -/
theorem ae_sampleGraph_homFree_of_absolutelyContinuous (W : Hypergraphon k Ω)
    (A : FiniteGraph k) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : Fin n → Measure Ω) [∀ i, IsProbabilityMeasure (ν i)] (hν : ∀ i, ν i ≪ μ)
    (hA : W.homDensity μ A.2 = 0) :
    ∀ᵐ x : SampleSpace k (Fin n) Ω ∂changedSampleMeasure ν, (W.sampleGraph x).HomFree A.2 :=
  (W.ae_sampleGraph_homFree A μ hA).filter_mono
    (changedSampleMeasure_absolutelyContinuous μ ν hν).ae_le

theorem ae_sampleGraph_homFreeFamily_of_absolutelyContinuous {ι : Type v} [Countable ι]
    (W : Hypergraphon k Ω) (F : ι → FiniteGraph k)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : Fin n → Measure Ω) [∀ i, IsProbabilityMeasure (ν i)] (hν : ∀ i, ν i ≪ μ)
    (hF : ∀ i, W.homDensity μ (F i).2 = 0) :
    ∀ᵐ x : SampleSpace k (Fin n) Ω ∂changedSampleMeasure ν,
      HomFreeFamily (fun i => (F i).2) (W.sampleGraph x) :=
  (W.ae_sampleGraph_homFreeFamily F μ hF).filter_mono
    (changedSampleMeasure_absolutelyContinuous μ ν hν).ae_le

end SingletonTransfer.Structure.Hypergraphon
