module

public import SingletonTransfer.Structure.HypergraphonConditionalPair
public import SingletonTransfer.Structure.HypergraphonPairTransform
public import SingletonTransfer.Structure.StationaritySamplingLaws
public import Mathlib.Probability.Kernel.WithDensity

/-! # The actual mean-zero pair-density perturbation and its realization -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.Hypergraphon

open MeasureTheory ProbabilityTheory Function Stationarity
open scoped unitInterval ENNReal

universe u
variable {Ω : Type u} [MeasurableSpace Ω]

/-- A bounded symmetric mean-zero change of pair density has a genuine symmetric sampler. -/
theorem exists_pairTiltSampler (a : Ω → Ω → I → ℝ)
    (ham : Measurable (fun p : (Ω × Ω) × I => a p.1.1 p.1.2 p.2))
    (hasym : ∀ x y u, a x y u = a y x u)
    (hab : ∀ x y u, ‖a x y u‖ ≤ 1) (hmean : ∀ x y, (∫ u : I, a x y u) = 0)
    (t : ℝ) (ht : |t| ≤ 1) :
    ∃ T : PairSampler Ω, ∀ x y, (volume : Measure I).map (T.value x y) =
      linearTilt volume (a x y) t := by
  let κ : Kernel (Ω × Ω) I := (Kernel.const (Ω × Ω) (volume : Measure I)).withDensity
    (fun p u => ENNReal.ofReal (1 + t * a p.1 p.2 u))
  have hm : Measurable (Function.uncurry (fun p : Ω × Ω => fun u : I =>
      ENNReal.ofReal (1 + t * a p.1 p.2 u))) := by
    exact (measurable_const.add (measurable_const.mul ham)).ennreal_ofReal
  have hκ (p : Ω × Ω) : κ p = linearTilt volume (a p.1 p.2) t := by
    dsimp only [κ]
    rw [Kernel.withDensity_apply _ hm]
    rfl
  have hnonneg (x y : Ω) : ∀ u : I, 0 ≤ 1 + t * a x y u :=
    linearTilt_nonneg_of_abs_le (by norm_num : (0 : ℝ) < 1)
      (fun u => hab x y u) (by simpa using ht)
  have hai (x y : Ω) : Integrable (a x y) (volume : Measure I) :=
    (integrable_const (1 : ℝ)).mono'
      (ham.comp ((show Measurable (fun _ : I => (x, y)) from measurable_const).prodMk measurable_id)).aestronglyMeasurable
      (ae_of_all _ (hab x y))
  let _ : IsMarkovKernel κ := ⟨fun p => by
    rw [hκ]
    exact linearTilt_probability volume (a p.1 p.2) (hai p.1 p.2) (hmean p.1 p.2) t
      (hnonneg p.1 p.2)⟩
  have hsym : ∀ x y, κ (x, y) = κ (y, x) := by
    intro x y
    rw [hκ, hκ]
    congr 1
    funext u
    exact hasym x y u
  obtain ⟨T, hTm, hTs, hTlaw⟩ := exists_symmetric_pair_realization κ hsym
  exact ⟨⟨T, hTm, hTs⟩, fun x y => (hTlaw x y).trans (hκ (x, y))⟩

variable {n : ℕ}

/-- The perturbation used in Lemma 3.2, formed from the actual conditional integrals. -/
def pairDeviation (W : Hypergraphon (n+3) Ω) (μ : Measure Ω) (x y : Ω) (u : I) : ℝ :=
  W.conditionalPairDensity μ x y u - W.pairKernel μ x y

@[fun_prop]
theorem measurable_pairDeviation (W : Hypergraphon (n+3) Ω) (μ : Measure Ω)
    [IsProbabilityMeasure μ] :
    Measurable (fun p : (Ω × Ω) × I => W.pairDeviation μ p.1.1 p.1.2 p.2) :=
  (W.measurable_conditionalPairDensity μ).sub ((W.measurable_pairKernel μ).comp measurable_fst)

theorem pairDeviation_symm (W : Hypergraphon (n+3) Ω) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (x y : Ω) (u : I) : W.pairDeviation μ x y u = W.pairDeviation μ y x u := by
  simp only [pairDeviation, W.conditionalPairDensity_symm μ x y u, W.pairKernel_symm μ x y]

theorem pairDeviation_norm_le_one (W : Hypergraphon (n+3) Ω) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (x y : Ω) (u : I) : ‖W.pairDeviation μ x y u‖ ≤ 1 := by
  rw [Real.norm_eq_abs]
  apply abs_le.mpr
  have hc0 := W.conditionalPairDensity_nonneg μ x y u
  have hc1 := W.conditionalPairDensity_le_one μ x y u
  have hK0 := W.pairKernel_nonneg μ x y
  have hK1 := W.pairKernel_le_one μ x y
  dsimp [pairDeviation]
  constructor <;> linarith

theorem integral_pairDeviation (W : Hypergraphon (n+3) Ω) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (x y : Ω) : (∫ u : I, W.pairDeviation μ x y u) = 0 := by
  have hi : Integrable (W.conditionalPairDensity μ x y) (volume : Measure I) :=
    Sampling.integrable_of_range_unit
      ((W.measurable_conditionalPairDensity μ).comp
        ((show Measurable (fun _ : I => (x, y)) from measurable_const).prodMk measurable_id))
      (fun u => ⟨W.conditionalPairDensity_nonneg μ x y u, W.conditionalPairDensity_le_one μ x y u⟩)
  unfold pairDeviation
  rw [integral_sub hi (integrable_const _), W.integral_conditionalPairDensity μ x y]
  simp

/-- Both signs of the actual conditional-density perturbation are represented by hypergraphons. -/
theorem exists_pairDeviationSampler (W : Hypergraphon (n+3) Ω) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (t : ℝ) (ht : |t| ≤ 1) :
    ∃ T : PairSampler Ω, ∀ x y, (volume : Measure I).map (T.value x y) =
      linearTilt volume (W.pairDeviation μ x y) t :=
  exists_pairTiltSampler (W.pairDeviation μ) (W.measurable_pairDeviation μ)
    (W.pairDeviation_symm μ) (W.pairDeviation_norm_le_one μ) (W.integral_pairDeviation μ) t ht

end SingletonTransfer.Structure.Hypergraphon
