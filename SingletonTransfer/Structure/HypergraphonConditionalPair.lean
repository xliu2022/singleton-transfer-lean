module

public import SingletonTransfer.Structure.HypergraphonResampling
public import SingletonTransfer.Structure.SamplingPositivity

/-! # The conditional pair density with its shared pair coordinate fixed -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.Hypergraphon

open MeasureTheory Function
open scoped unitInterval

universe u
variable {n : ℕ} {Ω : Type u} [MeasurableSpace Ω]

/-- The paper's `c_W(x,y,u)`, defined by its actual completion integral.
The old pair coordinate is overwritten and hence integrates out as an unused probability factor. -/
def conditionalPairDensity (W : Hypergraphon (n+3) Ω) (μ : Measure Ω) (x y : Ω) (u : I) : ℝ :=
  ∫ z, W.value (pairCoordinates x y (overwritePairCoordinate u z)) ∂pairCompletionMeasure μ

@[fun_prop]
theorem measurable_conditionalPairIntegrand (W : Hypergraphon (n+3) Ω) :
    Measurable (fun p : ((Ω × Ω) × I) × PairCompletion (n+1) Ω =>
      W.value (pairCoordinates p.1.1.1 p.1.1.2 (overwritePairCoordinate p.1.2 p.2))) := by
  apply W.measurable_value.comp
  unfold pairCoordinates overwritePairCoordinate
  fun_prop

@[fun_prop]
theorem measurable_conditionalPairDensity (W : Hypergraphon (n+3) Ω) (μ : Measure Ω)
    [IsProbabilityMeasure μ] :
    Measurable (fun p : (Ω × Ω) × I => W.conditionalPairDensity μ p.1.1 p.1.2 p.2) :=
  W.measurable_conditionalPairIntegrand.stronglyMeasurable.integral_prod_right'.measurable

theorem conditionalPairDensity_nonneg (W : Hypergraphon (n+3) Ω) (μ : Measure Ω)
    (x y : Ω) (u : I) : 0 ≤ W.conditionalPairDensity μ x y u := integral_nonneg fun _ => W.nonneg _

theorem integrable_conditionalPairCompletion (W : Hypergraphon (n+3) Ω) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (x y : Ω) (u : I) :
    Integrable (fun z => W.value (pairCoordinates x y (overwritePairCoordinate u z)))
      (pairCompletionMeasure μ) :=
  Sampling.integrable_of_range_unit
    (W.measurable_conditionalPairIntegrand.comp
      ((show Measurable (fun _ : PairCompletion (n+1) Ω => ((x, y), u)) from measurable_const).prodMk measurable_id))
    (fun _z => ⟨W.nonneg _, W.le_one _⟩)

theorem conditionalPairDensity_le_one (W : Hypergraphon (n+3) Ω) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (x y : Ω) (u : I) : W.conditionalPairDensity μ x y u ≤ 1 := by
  have h := integral_mono (W.integrable_conditionalPairCompletion μ x y u) (integrable_const (1 : ℝ))
    (fun z => W.le_one (pairCoordinates x y (overwritePairCoordinate u z)))
  simpa [conditionalPairDensity] using h

/-- Averaging the shared coordinate recovers exactly the actual pair kernel. -/
theorem integral_conditionalPairDensity (W : Hypergraphon (n+3) Ω) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (x y : Ω) :
    (∫ u : I, W.conditionalPairDensity μ x y u) = W.pairKernel μ x y := by
  let f : PairCompletion (n+1) Ω → ℝ := fun z => W.value (pairCoordinates x y z)
  have hfm : Measurable f := W.measurable_value.comp
    (measurable_pairCoordinates.comp
      ((show Measurable (fun _ : PairCompletion (n+1) Ω => (x, y)) from measurable_const).prodMk measurable_id))
  have hm := measurePreserving_overwritePairCoordinate (n := n) μ
  have he : (∫ p : I × PairCompletion (n+1) Ω,
      f (overwritePairCoordinate p.1 p.2) ∂(volume : Measure I).prod (pairCompletionMeasure μ)) =
      ∫ z, f z ∂pairCompletionMeasure μ := by
    have hex := integral_map_of_stronglyMeasurable
      (μ := (volume : Measure I).prod (pairCompletionMeasure (n := n+1) μ))
      hm.measurable hfm.stronglyMeasurable
    rw [hm.map_eq] at hex
    exact hex.symm
  have hi : Integrable (fun p : I × PairCompletion (n+1) Ω => f (overwritePairCoordinate p.1 p.2))
      ((volume : Measure I).prod (pairCompletionMeasure μ)) :=
    Sampling.integrable_of_range_unit (hfm.comp measurable_overwritePairCoordinate)
      (fun _ => ⟨W.nonneg _, W.le_one _⟩)
  rw [integral_prod _ hi] at he
  exact he

/-- Exchanging the two vertices fixes their unordered shared face. -/
theorem mapAuxFace_firstPairSwap_firstPairFace :
    mapAuxFace (firstPairSwap (n+1)).toEmbedding (firstPairFace n) = firstPairFace n := by
  apply Subtype.ext
  simp [mapAuxFace, firstPairFace, firstPairSwap, Finset.map_insert, Finset.map_singleton,
    Finset.pair_comm]

theorem overwritePairCoordinate_pairCompletionSwap (u : I) (z : PairCompletion (n+1) Ω) :
    pairCompletionSwap (overwritePairCoordinate u z) = overwritePairCoordinate u (pairCompletionSwap z) := by
  rw [pairCompletionSwap_apply, pairCompletionSwap_apply]
  apply Prod.ext
  · rfl
  · change (Function.update z.2 (firstPairFace n) u ∘ mapAuxFace (firstPairSwap (n+1)).toEmbedding) =
      Function.update (z.2 ∘ mapAuxFace (firstPairSwap (n+1)).toEmbedding) (firstPairFace n) u
    have h := Function.update_comp_eq_of_injective z.2
      (auxEquiv (firstPairSwap (n+1))).injective (firstPairFace n) u
    change Function.update z.2 (mapAuxFace (firstPairSwap (n+1)).toEmbedding (firstPairFace n)) u ∘
      mapAuxFace (firstPairSwap (n+1)).toEmbedding =
      Function.update (z.2 ∘ mapAuxFace (firstPairSwap (n+1)).toEmbedding) (firstPairFace n) u at h
    rwa [mapAuxFace_firstPairSwap_firstPairFace] at h

/-- The chosen conditional density is pointwise symmetric in its two vertices. -/
theorem conditionalPairDensity_symm (W : Hypergraphon (n+3) Ω) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (x y : Ω) (u : I) :
    W.conditionalPairDensity μ x y u = W.conditionalPairDensity μ y x u := by
  have he (z : PairCompletion (n+1) Ω) :
      W.value (pairCoordinates x y (overwritePairCoordinate u z)) =
      W.value (pairCoordinates y x (overwritePairCoordinate u (pairCompletionSwap z))) := by
    rw [← overwritePairCoordinate_pairCompletionSwap, ← restrict_firstPairSwap_pairCoordinates]
    exact (W.symmetric (firstPairSwap (n+1)) _).symm
  unfold conditionalPairDensity
  simp_rw [he]
  exact (measurePreserving_pairCompletionSwap μ).integral_comp'
    (fun z : PairCompletion (n+1) Ω => W.value (pairCoordinates y x (overwritePairCoordinate u z)))

end SingletonTransfer.Structure.Hypergraphon
