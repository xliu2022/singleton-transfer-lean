module

public import SingletonTransfer.Structure.ZeroKernelFinite
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import Mathlib.Tactic

/-!
# Integral conditional negativity and finite averaged kernels

The finite matrices in this file are actual integrals against probability
densities. Their conditional negativity is derived from the integral
hypothesis by testing a finite linear combination of simple functions.
-/

@[expose] public section

namespace SingletonTransfer.Structure.ZeroKernel

open MeasureTheory Set Filter
open scoped ENNReal BigOperators

local infixr:25 " →ₛ " => SimpleFunc

universe u v
variable {X : Type u} [MeasurableSpace X] {μ : Measure X}

/-- The paper's conditional negativity hypothesis, tested on real `L²`
functions whose integral vanishes. -/
def IntegralConditionallyNegative (μ : Measure X) (K : X → X → ℝ) : Prop :=
  ∀ f : X → ℝ, MemLp f 2 μ → (∫ x, f x ∂μ) = 0 →
    (∫ p : X × X, K p.1 p.2 * f p.1 * f p.2 ∂μ.prod μ) ≤ 0

/-- The actual integral bilinear form evaluated on simple functions. -/
noncomputable def simpleBilinear (μ : Measure X) (K : X → X → ℝ)
    (f g : X →ₛ ℝ) : ℝ :=
  ∫ p : X × X, K p.1 p.2 * f p.1 * g p.2 ∂μ.prod μ

theorem integrable_simpleBilinear {K : X → X → ℝ}
    (hK : Integrable (fun p : X × X => K p.1 p.2) (μ.prod μ))
    (f g : X →ₛ ℝ) :
    Integrable (fun p : X × X => K p.1 p.2 * f p.1 * g p.2) (μ.prod μ) := by
  obtain ⟨C, hC⟩ := f.exists_forall_norm_le
  obtain ⟨D, hD⟩ := g.exists_forall_norm_le
  exact (hK.mul_bdd (f.measurable.comp measurable_fst).aestronglyMeasurable
    (Eventually.of_forall fun p => hC p.1)).mul_bdd
      (g.measurable.comp measurable_snd).aestronglyMeasurable
      (Eventually.of_forall fun p => hD p.2)

private theorem simpleBilinear_add_left {K : X → X → ℝ}
    (hK : Integrable (fun p : X × X => K p.1 p.2) (μ.prod μ))
    (f g h : X →ₛ ℝ) :
    simpleBilinear μ K (f + g) h = simpleBilinear μ K f h + simpleBilinear μ K g h := by
  simp only [simpleBilinear, SimpleFunc.coe_add, Pi.add_apply, mul_add, add_mul]
  exact integral_add (integrable_simpleBilinear hK f h) (integrable_simpleBilinear hK g h)

private theorem simpleBilinear_add_right {K : X → X → ℝ}
    (hK : Integrable (fun p : X × X => K p.1 p.2) (μ.prod μ))
    (f g h : X →ₛ ℝ) :
    simpleBilinear μ K f (g + h) = simpleBilinear μ K f g + simpleBilinear μ K f h := by
  simp only [simpleBilinear, SimpleFunc.coe_add, Pi.add_apply, mul_add]
  exact integral_add (integrable_simpleBilinear hK f g) (integrable_simpleBilinear hK f h)

private theorem simpleBilinear_smul_left (K : X → X → ℝ)
    (f g : X →ₛ ℝ) (c : ℝ) :
    simpleBilinear μ K (c • f) g = c * simpleBilinear μ K f g := by
  unfold simpleBilinear
  simp only [SimpleFunc.coe_smul, Pi.smul_apply, smul_eq_mul]
  have heq : (fun p : X × X => K p.1 p.2 * (c * f p.1) * g p.2) =
      fun p => c * (K p.1 p.2 * f p.1 * g p.2) := by funext p; ring
  rw [heq, integral_const_mul]

private theorem simpleBilinear_smul_right (K : X → X → ℝ)
    (f g : X →ₛ ℝ) (c : ℝ) :
    simpleBilinear μ K f (c • g) = c * simpleBilinear μ K f g := by
  unfold simpleBilinear
  simp only [SimpleFunc.coe_smul, Pi.smul_apply, smul_eq_mul]
  have heq : (fun p : X × X => K p.1 p.2 * f p.1 * (c * g p.2)) =
      fun p => c * (K p.1 p.2 * f p.1 * g p.2) := by funext p; ring
  rw [heq, integral_const_mul]

private theorem simpleBilinear_sum_left {K : X → X → ℝ}
    (hK : Integrable (fun p : X × X => K p.1 p.2) (μ.prod μ))
    {I : Type v} (s : Finset I) (f : I → X →ₛ ℝ) (g : X →ₛ ℝ) :
    simpleBilinear μ K (∑ i ∈ s, f i) g = ∑ i ∈ s, simpleBilinear μ K (f i) g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [simpleBilinear]
  | insert i s hi hs => simp only [Finset.sum_insert hi, simpleBilinear_add_left hK, hs]

private theorem simpleBilinear_sum_right {K : X → X → ℝ}
    (hK : Integrable (fun p : X × X => K p.1 p.2) (μ.prod μ))
    {I : Type v} (s : Finset I) (f : X →ₛ ℝ) (g : I → X →ₛ ℝ) :
    simpleBilinear μ K f (∑ i ∈ s, g i) = ∑ i ∈ s, simpleBilinear μ K f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [simpleBilinear]
  | insert i s hi hs => simp only [Finset.sum_insert hi, simpleBilinear_add_right hK, hs]

private theorem integral_simple_sum [IsFiniteMeasure μ]
    {I : Type v} (s : Finset I) (f : I → X →ₛ ℝ) :
    (∫ x, (∑ i ∈ s, f i) x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi hs =>
    simp only [Finset.sum_insert hi, SimpleFunc.coe_add, Pi.add_apply]
    rw [integral_add (f i).integrable_of_isFiniteMeasure
      (∑ j ∈ s, f j).integrable_of_isFiniteMeasure, hs]

/-- Averaging an integrally conditionally negative kernel against any finite
family of simple probability densities gives a conditionally negative matrix.
The densities need not be disjoint. -/
theorem simpleMatrix_conditionallyNegative [IsFiniteMeasure μ]
    {K : X → X → ℝ}
    (hK : Integrable (fun p : X × X => K p.1 p.2) (μ.prod μ))
    (hneg : IntegralConditionallyNegative μ K)
    {I : Type v} [Fintype I] (f : I → X →ₛ ℝ)
    (hmass : ∀ i, (∫ x, f i x ∂μ) = 1) :
    ConditionallyNegative (fun i j => simpleBilinear μ K (f i) (f j)) := by
  intro c hc
  let g : X →ₛ ℝ := ∑ i, c i • f i
  have hgmean : (∫ x, g x ∂μ) = 0 := by
    rw [show g = ∑ i, c i • f i from rfl, integral_simple_sum]
    simpa only [SimpleFunc.coe_smul, Pi.smul_apply, smul_eq_mul,
      integral_const_mul, hmass, mul_one] using hc
  have h := hneg g (g.memLp_of_isFiniteMeasure 2 μ) hgmean
  change simpleBilinear μ K g g ≤ 0 at h
  have heq : simpleBilinear μ K g g =
      bilinear (fun i j => simpleBilinear μ K (f i) (f j)) c c := by
    simp only [g, simpleBilinear_sum_left hK, simpleBilinear_sum_right hK,
      simpleBilinear_smul_left, simpleBilinear_smul_right, bilinear]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rwa [← heq]

theorem simpleBilinear_symm [SFinite μ] {K : X → X → ℝ}
    (hsym : ∀ x y, K x y = K y x) (f g : X →ₛ ℝ) :
    simpleBilinear μ K f g = simpleBilinear μ K g f := by
  unfold simpleBilinear
  rw [← integral_prod_swap (fun p : X × X => K p.1 p.2 * f p.1 * g p.2)]
  apply integral_congr_ae
  filter_upwards with p
  simp only [Prod.fst_swap, Prod.snd_swap, hsym p.2 p.1]
  ring

theorem simpleBilinear_nonneg {K : X → X → ℝ} (hK : ∀ x y, 0 ≤ K x y)
    (f g : X →ₛ ℝ) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) :
    0 ≤ simpleBilinear μ K f g :=
  integral_nonneg fun p => mul_nonneg (mul_nonneg (hK p.1 p.2) (hf p.1)) (hg p.2)

/-- Normalized restriction of the constant density to a measurable set. -/
noncomputable def normalizedIndicator (μ : Measure X) (s : Set X) : X →ₛ ℝ :=
  (SimpleFunc.const X (μ.real s)⁻¹).restrict s

theorem normalizedIndicator_nonneg (s : Set X) (x : X) :
    0 ≤ normalizedIndicator μ s x := by
  classical
  by_cases hs : MeasurableSet s
  · simp only [normalizedIndicator, SimpleFunc.coe_restrict _ hs, SimpleFunc.coe_const]
    exact Set.indicator_nonneg (fun _ _ => inv_nonneg.mpr ENNReal.toReal_nonneg) x
  · simp [normalizedIndicator, SimpleFunc.restrict_of_not_measurable hs]

theorem integral_normalizedIndicator [IsFiniteMeasure μ] {s : Set X}
    (hs : MeasurableSet s) (hpos : 0 < μ s) :
    (∫ x, normalizedIndicator μ s x ∂μ) = 1 := by
  have hreal : μ.real s ≠ 0 := ne_of_gt (ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _))
  simp [normalizedIndicator, SimpleFunc.coe_restrict _ hs, integral_indicator hs,
    smul_eq_mul, hreal]

/-- The bilinear form on normalized indicators is the usual rectangular
average, including the convention that a zero-mass rectangle has average zero. -/
theorem simpleBilinear_normalizedIndicator {K : X → X → ℝ} {s t : Set X}
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    simpleBilinear μ K (normalizedIndicator μ s) (normalizedIndicator μ t) =
      (μ.real s)⁻¹ * (μ.real t)⁻¹ * ∫ p in s ×ˢ t, K p.1 p.2 ∂μ.prod μ := by
  classical
  unfold simpleBilinear
  simp only [normalizedIndicator, SimpleFunc.coe_restrict _ hs,
    SimpleFunc.coe_restrict _ ht, SimpleFunc.coe_const]
  have heq :
      (fun p : X × X => K p.1 p.2 * s.indicator (Function.const X (μ.real s)⁻¹) p.1 *
        t.indicator (Function.const X (μ.real t)⁻¹) p.2) =
      (s ×ˢ t).indicator (fun p => (μ.real s)⁻¹ * (μ.real t)⁻¹ * K p.1 p.2) := by
    funext p
    by_cases hps : p.1 ∈ s <;> by_cases hpt : p.2 ∈ t <;>
      simp [hps, hpt]
    ring
  rw [heq, integral_indicator (hs.prod ht), integral_const_mul]

/-- Three normalized indicator tests give the rectangular, mass-weighted
quasi-triangle inequality. -/
theorem rectangular_quasi_triangle [IsFiniteMeasure μ] {K : X → X → ℝ}
    (hK : Integrable (fun p : X × X => K p.1 p.2) (μ.prod μ))
    (hneg : IntegralConditionallyNegative μ K)
    (hsym : ∀ x y, K x y = K y x) (hpos : ∀ x y, 0 ≤ K x y)
    {a b c : Set X} (ha : MeasurableSet a) (hb : MeasurableSet b) (hc : MeasurableSet c)
    (hma : 0 < μ a) (hmb : 0 < μ b) (hmc : 0 < μ c) :
    μ.real b * (∫ p in a ×ˢ c, K p.1 p.2 ∂μ.prod μ) ≤
      2 * μ.real c * (∫ p in a ×ˢ b, K p.1 p.2 ∂μ.prod μ) +
      2 * μ.real a * (∫ p in b ×ˢ c, K p.1 p.2 ∂μ.prod μ) := by
  let f : Fin 3 → X →ₛ ℝ := ![normalizedIndicator μ a,
    normalizedIndicator μ b, normalizedIndicator μ c]
  have hmass : ∀ i, (∫ x, f i x ∂μ) = 1 := by
    intro i
    fin_cases i
    · exact integral_normalizedIndicator ha hma
    · exact integral_normalizedIndicator hb hmb
    · exact integral_normalizedIndicator hc hmc
  have h := quasi_triangle (simpleMatrix_conditionallyNegative hK hneg f hmass)
    (fun i j => simpleBilinear_symm hsym (f i) (f j))
    (fun i j => simpleBilinear_nonneg hpos (f i) (f j)
      (by fin_cases i <;> exact normalizedIndicator_nonneg _)
      (by fin_cases j <;> exact normalizedIndicator_nonneg _)) 0 1 2
  change simpleBilinear μ K (normalizedIndicator μ a) (normalizedIndicator μ c) ≤
    2 * simpleBilinear μ K (normalizedIndicator μ a) (normalizedIndicator μ b) +
    2 * simpleBilinear μ K (normalizedIndicator μ b) (normalizedIndicator μ c) at h
  rw [simpleBilinear_normalizedIndicator ha hc, simpleBilinear_normalizedIndicator ha hb,
    simpleBilinear_normalizedIndicator hb hc] at h
  have hra : μ.real a ≠ 0 := ne_of_gt (ENNReal.toReal_pos hma.ne' (measure_ne_top _ _))
  have hrb : μ.real b ≠ 0 := ne_of_gt (ENNReal.toReal_pos hmb.ne' (measure_ne_top _ _))
  have hrc : μ.real c ≠ 0 := ne_of_gt (ENNReal.toReal_pos hmc.ne' (measure_ne_top _ _))
  have hscale := mul_le_mul_of_nonneg_left h
    (show 0 ≤ μ.real a * μ.real b * μ.real c by positivity)
  convert hscale using 1 <;> field_simp

end SingletonTransfer.Structure.ZeroKernel
