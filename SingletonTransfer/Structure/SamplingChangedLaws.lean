module

public import SingletonTransfer.Structure.SamplingHomFree

/-! # Independent nonidentical vertex laws in a genuine finite sample -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.Hypergraphon

open MeasureTheory Sampling
open scoped unitInterval

universe u v w
variable {k : ℕ} {Ω : Type u} [MeasurableSpace Ω]
variable {U : Type v} {V : Type w} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]

def coordinateMeasureWith (ν : V → Measure Ω) : Measure (Coordinates k V Ω) :=
  (Measure.pi ν).prod (Measure.pi fun _ : AuxFace k V => (volume : Measure I))

instance coordinateMeasureWith_probability (ν : V → Measure Ω)
    [∀ i, IsProbabilityMeasure (ν i)] :
    IsProbabilityMeasure (coordinateMeasureWith (k := k) ν) := by
  unfold coordinateMeasureWith
  infer_instance

theorem coordinateMeasureWith_const (μ : Measure Ω) :
    coordinateMeasureWith (k := k) (fun _ : V => μ) = coordinateMeasure μ := rfl

theorem coordinateMeasureWith_absolutelyContinuous (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : V → Measure Ω) [∀ i, IsProbabilityMeasure (ν i)] (hν : ∀ i, ν i ≪ μ) :
    coordinateMeasureWith (k := k) ν ≪ coordinateMeasure μ :=
  (absolutelyContinuous_pi ν (fun _ => μ) hν).prod Measure.AbsolutelyContinuous.rfl

/-- Restriction retains exactly the nonidentical laws of the selected labels. -/
theorem measurePreserving_restrict_with (ν : V → Measure Ω) [∀ i, IsProbabilityMeasure (ν i)]
    (f : U ↪ V) : MeasurePreserving (restrict (k := k) f)
      (coordinateMeasureWith ν) (coordinateMeasureWith (fun i => ν (f i))) :=
  (measurePreserving_coordinateRestriction ν f).prod
    (measurePreserving_coordinateRestriction (fun _ : AuxFace k V => (volume : Measure I))
      (auxFaceEmbedding f))

theorem integral_restrict_with (ν : V → Measure Ω) [∀ i, IsProbabilityMeasure (ν i)]
    (f : U ↪ V) {g : Coordinates k U Ω → ℝ} (hg : Measurable g) :
    (∫ x, g (restrict f x) ∂coordinateMeasureWith ν) =
      ∫ x, g x ∂coordinateMeasureWith (fun i => ν (f i)) := by
  have hm := measurePreserving_restrict_with (k := k) ν f
  rw [← hm.map_eq]
  exact (integral_map_of_stronglyMeasurable hm.measurable hg.stronglyMeasurable).symm

def sampleMeasureWith (ν : V → Measure Ω) : Measure (SampleSpace k V Ω) :=
  (coordinateMeasureWith ν).prod (Measure.pi fun _ : EdgeSet k V => (volume : Measure I))

instance sampleMeasureWith_probability (ν : V → Measure Ω)
    [∀ i, IsProbabilityMeasure (ν i)] :
    IsProbabilityMeasure (sampleMeasureWith (k := k) ν) := by
  unfold sampleMeasureWith
  infer_instance

theorem sampleMeasureWith_const (μ : Measure Ω) :
    sampleMeasureWith (k := k) (fun _ : V => μ) = sampleMeasure μ := rfl

theorem sampleMeasureWith_absolutelyContinuous (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : V → Measure Ω) [∀ i, IsProbabilityMeasure (ν i)] (hν : ∀ i, ν i ≪ μ) :
    sampleMeasureWith (k := k) ν ≪ sampleMeasure μ :=
  (coordinateMeasureWith_absolutelyContinuous μ ν hν).prod Measure.AbsolutelyContinuous.rfl

omit [Fintype V] [DecidableEq V] [MeasurableSpace Ω] in
theorem restrict_refl (x : Coordinates k V Ω) : restrict (Function.Embedding.refl V) x = x := by
  apply Prod.ext
  · rfl
  · funext s
    have hs : mapAuxFace (Function.Embedding.refl V) s = s := by
      apply Subtype.ext
      exact Finset.map_refl
    change x.2 (mapAuxFace (Function.Embedding.refl V) s) = x.2 s
    rw [hs]

theorem integrable_homMapIndicator_with (W : Hypergraphon k Ω) (A : KGraph k U) (f : U → V)
    (ν : V → Measure Ω) [∀ i, IsProbabilityMeasure (ν i)] :
    Integrable (W.homMapIndicator A f) (sampleMeasureWith ν) :=
  integrable_of_range_unit (W.measurable_homMapIndicator A f) (W.homMapIndicator_range A f)

/-- With nonidentical vertex laws, the identity map still gives exactly the
actual base homomorphism integral after integrating the independent edge coins. -/
theorem integral_homMapIndicator_refl_with (W : Hypergraphon k Ω) (Q : KGraph k V)
    (ν : V → Measure Ω) [∀ i, IsProbabilityMeasure (ν i)] :
    (∫ x, W.homMapIndicator Q (Function.Embedding.refl V) x ∂sampleMeasureWith ν) =
      ∫ x, W.homIntegrand Q x ∂coordinateMeasureWith ν := by
  rw [sampleMeasureWith, integral_prod _ (W.integrable_homMapIndicator_with Q _ ν)]
  simp_rw [integral_homMapIndicator_coins, restrict_refl]

end SingletonTransfer.Structure.Hypergraphon
