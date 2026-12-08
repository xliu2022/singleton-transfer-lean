module

public import SingletonTransfer.Structure.ZeroKernelIntegral
public import SingletonTransfer.Structure.KernelPartitionBoxes

/-!
# From integral conditional negativity to the almost-everywhere triangle bound

All measures in this file are finite; no topology, separability or atomlessness
assumption is needed. Three normalized indicator tests yield positivity of the
triangle defect on every measurable box. The generating-semiring sign theorem
then gives the pointwise inequality outside a null set in the triple product.
-/

@[expose] public section

namespace SingletonTransfer.Structure.ZeroKernel

open MeasureTheory Set Filter
open scoped ENNReal BigOperators

universe u
variable {X : Type u} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

/-- The expression whose nonnegativity is the squared triangle inequality. -/
def triangleDefect (K : X → X → ℝ) (p : (X × X) × X) : ℝ :=
  2 * K p.1.1 p.1.2 + 2 * K p.1.2 p.2 - K p.1.1 p.2

private theorem setIntegral_pair01 (K : X → X → ℝ) (a b c : Set X) :
    (∫ p in (a ×ˢ b) ×ˢ c, K p.1.1 p.1.2 ∂((μ.prod μ).prod μ)) =
      μ.real c * ∫ p in a ×ˢ b, K p.1 p.2 ∂μ.prod μ := by
  rw [← Measure.prod_restrict, integral_fun_fst (fun p : X × X => K p.1 p.2)]
  simp only [measureReal_restrict_apply_univ, smul_eq_mul]

private theorem setIntegral_pair02 {K : X → X → ℝ}
    (hK : Integrable (fun p : X × X => K p.1 p.2) (μ.prod μ))
    (h02 : Integrable (fun p : (X × X) × X => K p.1.1 p.2) ((μ.prod μ).prod μ))
    (a b c : Set X) :
    (∫ p in (a ×ˢ b) ×ˢ c, K p.1.1 p.2 ∂((μ.prod μ).prod μ)) =
      μ.real b * ∫ p in a ×ˢ c, K p.1 p.2 ∂μ.prod μ := by
  rw [setIntegral_prod _ h02.integrableOn, ← Measure.prod_restrict a b,
    integral_fun_fst (fun x : X => ∫ z in c, K x z ∂μ)]
  simp only [measureReal_restrict_apply_univ, smul_eq_mul]
  rw [← setIntegral_prod _ hK.integrableOn]

private theorem setIntegral_pair12 {K : X → X → ℝ}
    (hK : Integrable (fun p : X × X => K p.1 p.2) (μ.prod μ))
    (h12 : Integrable (fun p : (X × X) × X => K p.1.2 p.2) ((μ.prod μ).prod μ))
    (a b c : Set X) :
    (∫ p in (a ×ˢ b) ×ˢ c, K p.1.2 p.2 ∂((μ.prod μ).prod μ)) =
      μ.real a * ∫ p in b ×ˢ c, K p.1 p.2 ∂μ.prod μ := by
  rw [setIntegral_prod _ h12.integrableOn, ← Measure.prod_restrict a b,
    integral_fun_snd (fun y : X => ∫ z in c, K y z ∂μ)]
  simp only [measureReal_restrict_apply_univ, smul_eq_mul]
  rw [← setIntegral_prod _ hK.integrableOn]

private theorem integrable_kernel_lifts {K : X → X → ℝ}
    (hK : Measurable (fun p : X × X => K p.1 p.2))
    (hbound : ∀ x y, ‖K x y‖ ≤ 1) :
    Integrable (fun p : X × X => K p.1 p.2) (μ.prod μ) ∧
    Integrable (fun p : (X × X) × X => K p.1.1 p.1.2) ((μ.prod μ).prod μ) ∧
    Integrable (fun p : (X × X) × X => K p.1.1 p.2) ((μ.prod μ).prod μ) ∧
    Integrable (fun p : (X × X) × X => K p.1.2 p.2) ((μ.prod μ).prod μ) := by
  refine ⟨Integrable.of_bound hK.aestronglyMeasurable 1
    (Eventually.of_forall fun p => hbound p.1 p.2), ?_, ?_, ?_⟩
  · exact Integrable.of_bound (hK.comp measurable_fst).aestronglyMeasurable 1
      (Eventually.of_forall fun p => hbound p.1.1 p.1.2)
  · exact Integrable.of_bound
      (hK.comp (measurable_fst.fst.prodMk measurable_snd)).aestronglyMeasurable 1
      (Eventually.of_forall fun p => hbound p.1.1 p.2)
  · exact Integrable.of_bound
      (hK.comp (measurable_fst.snd.prodMk measurable_snd)).aestronglyMeasurable 1
      (Eventually.of_forall fun p => hbound p.1.2 p.2)

/-- The conditional-negativity hypothesis implies the squared triangle bound
almost everywhere on the actual triple product measure. -/
theorem ae_quasi_triangle_of_integralConditionallyNegative
    {K : X → X → ℝ} (hK : Measurable (fun p : X × X => K p.1 p.2))
    (hneg : IntegralConditionallyNegative μ K)
    (hsym : ∀ x y, K x y = K y x)
    (hrange : ∀ x y, 0 ≤ K x y ∧ K x y ≤ 1) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, ∀ᵐ z ∂μ, K x z ≤ 2 * K x y + 2 * K y z := by
  have hbound : ∀ x y, ‖K x y‖ ≤ 1 := by
    intro x y
    rw [Real.norm_of_nonneg (hrange x y).1]
    exact (hrange x y).2
  obtain ⟨hKint, h01, h02, h12⟩ := integrable_kernel_lifts (μ := μ) hK hbound
  have hdefect : Integrable (triangleDefect K) ((μ.prod μ).prod μ) :=
    ((h01.const_mul 2).add (h12.const_mul 2)).sub h02
  have hdefectBound : ∀ p, ‖triangleDefect K p‖ ≤ 5 := by
    intro p
    rw [Real.norm_eq_abs, abs_le]
    have hxy := hrange p.1.1 p.1.2
    have hyz := hrange p.1.2 p.2
    have hxz := hrange p.1.1 p.2
    dsimp [triangleDefect]
    constructor <;> linarith
  have hbox : ∀ a b c : Set X, MeasurableSet a → MeasurableSet b → MeasurableSet c →
      0 ≤ ∫ p in (a ×ˢ b) ×ˢ c, triangleDefect K p ∂((μ.prod μ).prod μ) := by
    intro a b c ha hb hc
    by_cases hma : μ a = 0
    · have hm : ((μ.prod μ).prod μ) ((a ×ˢ b) ×ˢ c) = 0 := by
        simp [Measure.prod_prod, hma]
      simp [Measure.restrict_eq_zero.mpr hm]
    by_cases hmb : μ b = 0
    · have hm : ((μ.prod μ).prod μ) ((a ×ˢ b) ×ˢ c) = 0 := by
        simp [Measure.prod_prod, hmb]
      simp [Measure.restrict_eq_zero.mpr hm]
    by_cases hmc : μ c = 0
    · have hm : ((μ.prod μ).prod μ) ((a ×ˢ b) ×ˢ c) = 0 := by
        simp [Measure.prod_prod, hmc]
      simp [Measure.restrict_eq_zero.mpr hm]
    have hrect := rectangular_quasi_triangle hKint hneg hsym (fun x y => (hrange x y).1)
      ha hb hc (pos_iff_ne_zero.mpr hma) (pos_iff_ne_zero.mpr hmb) (pos_iff_ne_zero.mpr hmc)
    change 0 ≤ ∫ p in (a ×ˢ b) ×ˢ c,
      2 * K p.1.1 p.1.2 + 2 * K p.1.2 p.2 - K p.1.1 p.2 ∂((μ.prod μ).prod μ)
    have hsum : Integrable (fun p : (X × X) × X =>
        2 * K p.1.1 p.1.2 + 2 * K p.1.2 p.2) ((μ.prod μ).prod μ) :=
      (h01.const_mul 2).add (h12.const_mul 2)
    rw [integral_sub hsum.integrableOn h02.integrableOn,
      integral_add (h01.const_mul 2).integrableOn (h12.const_mul 2).integrableOn,
      integral_const_mul, integral_const_mul,
      setIntegral_pair01, setIntegral_pair12 hKint h12, setIntegral_pair02 hKint h02]
    linarith
  have hAE := ae_nonneg_of_box_integrals hdefect (by norm_num : (0 : ℝ) < 5)
    hdefectBound hbox
  have hAE' := Measure.ae_ae_of_ae_prod hAE
  have hAE'' := Measure.ae_ae_of_ae_prod hAE'
  filter_upwards [hAE''] with x hx
  filter_upwards [hx] with y hy
  filter_upwards [hy] with z hz
  exact sub_nonneg.mp hz

end SingletonTransfer.Structure.ZeroKernel
