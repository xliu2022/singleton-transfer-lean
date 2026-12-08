module

public import SingletonTransfer.Structure.StationarityPairPerturbation

/-!
# The actual conditional-pair variance identity

The perturbation is `a(x,y,u) = c(x,y,u) - K(x,y)`, and its integral in the
shared coordinate is zero.  Consequently its first variation is precisely
its squared norm.  A vanishing first variation forces the shared-coordinate
dependence to vanish almost everywhere.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Structure.Hypergraphon

open MeasureTheory
open scoped unitInterval

universe u
variable {n : ℕ} {Ω : Type u} [MeasurableSpace Ω]

theorem integrable_pairDeviation (W : Hypergraphon (n + 3) Ω) (μ : Measure Ω)
    [IsProbabilityMeasure μ] :
    Integrable (fun p : (Ω × Ω) × I => W.pairDeviation μ p.1.1 p.1.2 p.2)
      ((μ.prod μ).prod (volume : Measure I)) :=
  (integrable_const (1 : ℝ)).mono' (W.measurable_pairDeviation μ).aestronglyMeasurable
    (ae_of_all _ (fun p => W.pairDeviation_norm_le_one μ p.1.1 p.1.2 p.2))

theorem integrable_pairDeviation_sq (W : Hypergraphon (n + 3) Ω) (μ : Measure Ω)
    [IsProbabilityMeasure μ] :
    Integrable (fun p : (Ω × Ω) × I => (W.pairDeviation μ p.1.1 p.1.2 p.2) ^ 2)
      ((μ.prod μ).prod (volume : Measure I)) := by
  apply (integrable_const (1 : ℝ)).mono'
    ((W.measurable_pairDeviation μ).pow_const 2).aestronglyMeasurable
  apply ae_of_all
  intro p
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (W.pairDeviation_norm_le_one μ p.1.1 p.1.2 p.2)

theorem integrable_pairKernel_mul_pairDeviation (W : Hypergraphon (n + 3) Ω)
    (μ : Measure Ω) [IsProbabilityMeasure μ] :
    Integrable (fun p : (Ω × Ω) × I =>
      W.pairKernel μ p.1.1 p.1.2 * W.pairDeviation μ p.1.1 p.1.2 p.2)
      ((μ.prod μ).prod (volume : Measure I)) := by
  apply (integrable_const (1 : ℝ)).mono'
    (((W.measurable_pairKernel μ).comp measurable_fst).mul
      (W.measurable_pairDeviation μ)).aestronglyMeasurable
  apply ae_of_all
  intro p
  change ‖W.pairKernel μ p.1.1 p.1.2 * W.pairDeviation μ p.1.1 p.1.2 p.2‖ ≤ 1
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (W.pairKernel_nonneg μ p.1.1 p.1.2)]
  exact (mul_le_mul (W.pairKernel_le_one μ p.1.1 p.1.2)
    (W.pairDeviation_norm_le_one μ p.1.1 p.1.2 p.2) (norm_nonneg _) zero_le_one).trans_eq
      (one_mul 1)

theorem integrable_conditionalPairDensity_mul_pairDeviation (W : Hypergraphon (n + 3) Ω)
    (μ : Measure Ω) [IsProbabilityMeasure μ] :
    Integrable (fun p : (Ω × Ω) × I =>
      W.conditionalPairDensity μ p.1.1 p.1.2 p.2 * W.pairDeviation μ p.1.1 p.1.2 p.2)
      ((μ.prod μ).prod (volume : Measure I)) := by
  apply (integrable_const (1 : ℝ)).mono'
    ((W.measurable_conditionalPairDensity μ).mul
      (W.measurable_pairDeviation μ)).aestronglyMeasurable
  apply ae_of_all
  intro p
  change ‖W.conditionalPairDensity μ p.1.1 p.1.2 p.2 *
    W.pairDeviation μ p.1.1 p.1.2 p.2‖ ≤ 1
  rw [norm_mul, Real.norm_eq_abs,
    abs_of_nonneg (W.conditionalPairDensity_nonneg μ p.1.1 p.1.2 p.2)]
  exact (mul_le_mul (W.conditionalPairDensity_le_one μ p.1.1 p.1.2 p.2)
    (W.pairDeviation_norm_le_one μ p.1.1 p.1.2 p.2) (norm_nonneg _) zero_le_one).trans_eq
      (one_mul 1)

/-- The kernel term vanishes by integrating the mean-zero shared-coordinate perturbation. -/
theorem integral_pairKernel_mul_pairDeviation_eq_zero (W : Hypergraphon (n + 3) Ω)
    (μ : Measure Ω) [IsProbabilityMeasure μ] :
    (∫ p : (Ω × Ω) × I,
      W.pairKernel μ p.1.1 p.1.2 * W.pairDeviation μ p.1.1 p.1.2 p.2
      ∂((μ.prod μ).prod (volume : Measure I))) = 0 := by
  rw [integral_prod _ (W.integrable_pairKernel_mul_pairDeviation μ)]
  simp_rw [integral_const_mul, W.integral_pairDeviation μ, mul_zero]
  exact integral_zero _ _

/-- The first variation in the actual pair-deviation direction is its variance. -/
theorem integral_conditionalPairDensity_mul_pairDeviation_eq_variance
    (W : Hypergraphon (n + 3) Ω) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    (∫ p : (Ω × Ω) × I,
      W.conditionalPairDensity μ p.1.1 p.1.2 p.2 * W.pairDeviation μ p.1.1 p.1.2 p.2
      ∂((μ.prod μ).prod (volume : Measure I))) =
    ∫ p : (Ω × Ω) × I, (W.pairDeviation μ p.1.1 p.1.2 p.2) ^ 2
      ∂((μ.prod μ).prod (volume : Measure I)) := by
  have he (p : (Ω × Ω) × I) :
      W.conditionalPairDensity μ p.1.1 p.1.2 p.2 * W.pairDeviation μ p.1.1 p.1.2 p.2 =
        (W.pairDeviation μ p.1.1 p.1.2 p.2) ^ 2 +
          W.pairKernel μ p.1.1 p.1.2 * W.pairDeviation μ p.1.1 p.1.2 p.2 := by
    unfold pairDeviation
    ring
  simp_rw [he]
  rw [integral_add (W.integrable_pairDeviation_sq μ)
    (W.integrable_pairKernel_mul_pairDeviation μ),
    W.integral_pairKernel_mul_pairDeviation_eq_zero μ, add_zero]

/-- A zero first variation forces the conditional pair density to equal the
pair kernel almost everywhere on the full vertex-pair/shared-coordinate law. -/
theorem conditionalPairDensity_eq_pairKernel_ae_of_firstVariation_zero
    (W : Hypergraphon (n + 3) Ω) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hzero : (∫ p : (Ω × Ω) × I,
      W.conditionalPairDensity μ p.1.1 p.1.2 p.2 * W.pairDeviation μ p.1.1 p.1.2 p.2
      ∂((μ.prod μ).prod (volume : Measure I))) = 0) :
    ∀ᵐ p : (Ω × Ω) × I ∂((μ.prod μ).prod (volume : Measure I)),
      W.conditionalPairDensity μ p.1.1 p.1.2 p.2 = W.pairKernel μ p.1.1 p.1.2 := by
  rw [W.integral_conditionalPairDensity_mul_pairDeviation_eq_variance μ] at hzero
  have hae := (integral_eq_zero_iff_of_nonneg
    (fun p : (Ω × Ω) × I => sq_nonneg (W.pairDeviation μ p.1.1 p.1.2 p.2))
    (W.integrable_pairDeviation_sq μ)).mp hzero
  filter_upwards [hae] with p hp
  have ha : W.pairDeviation μ p.1.1 p.1.2 p.2 = 0 := by
    exact sq_eq_zero_iff.mp hp
  exact sub_eq_zero.mp ha

end SingletonTransfer.Structure.Hypergraphon
