module

public import SingletonTransfer.Structure.Hypergraphon
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Algebra.Polynomial.Inductions
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Actual finite-product variations of bounded integrals

A two-sided local maximum of the integral under multiplicative tilts has
zero linear coefficient and nonpositive quadratic coefficient.  The
polynomial is constructed from the actual integrals; its coefficients are
not assumptions or fields in a variational structure.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.Stationarity

open MeasureTheory Polynomial Filter
open scoped BigOperators Topology

/-- The first coefficient of a polynomial vanishes at an interior local maximum. -/
theorem polynomial_coeff_one_eq_zero (p : ℝ[X]) (h : IsLocalMax p.eval 0) :
    p.coeff 1 = 0 := by
  simpa [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative] using
    h.hasDerivAt_eq_zero (p.hasDerivAt 0)

/-- The second coefficient is nonpositive, without assuming a quadratic truncation. -/
theorem polynomial_coeff_two_nonpos (p : ℝ[X]) (h : IsLocalMax p.eval 0) :
    p.coeff 2 ≤ 0 := by
  have h₁ := polynomial_coeff_one_eq_zero p h
  have hex (t : ℝ) : p.eval t = t^2 * p.divX.divX.eval t + p.coeff 0 := by
    have he₁ := congrArg (Polynomial.eval t) (Polynomial.X_mul_divX_add p)
    have he₂ := congrArg (Polynomial.eval t) (Polynomial.X_mul_divX_add p.divX)
    simp only [eval_add, eval_mul, eval_X, eval_C, coeff_divX] at he₁ he₂
    rw [h₁] at he₂
    rw [← he₁, ← he₂]
    ring
  have hbound : ∀ᶠ t : ℝ in 𝓝[≠] 0, p.divX.divX.eval t ≤ 0 := by
    have hm : ∀ᶠ t : ℝ in 𝓝[≠] 0, p.eval t ≤ p.eval 0 :=
      h.filter_mono inf_le_left
    filter_upwards [hm, self_mem_nhdsWithin] with t ht hne
    have hn : t ≠ 0 := hne
    rw [hex, ← Polynomial.coeff_zero_eq_eval_zero] at ht
    exact nonpos_of_mul_nonpos_left (by linarith) (sq_pos_of_ne_zero hn)
  have hlim := (p.divX.divX.hasDerivAt 0).continuousAt.tendsto.mono_left
    (show 𝓝[≠] (0 : ℝ) ≤ 𝓝 0 from inf_le_left)
  simpa only [← Polynomial.coeff_zero_eq_eval_zero, coeff_divX, Nat.reduceAdd] using le_of_tendsto hlim hbound

variable {X ι : Type*} [MeasurableSpace X] [Fintype ι] [DecidableEq ι]

/-- The actual expectation after changing finitely many sampling factors. -/
def tiltedExpectation (μ : Measure X) (W : X → ℝ) (a : ι → X → ℝ) (t : ℝ) : ℝ :=
  ∫ x, W x * ∏ i, (1 + t * a i x) ∂μ

/-- The finite polynomial obtained by expanding the product inside the integral. -/
def variationPolynomial (μ : Measure X) (W : X → ℝ) (a : ι → X → ℝ) : ℝ[X] :=
  ∑ S : Finset ι, C (∫ x, W x * ∏ i ∈ S, a i x ∂μ) * Polynomial.X^S.card

omit [DecidableEq ι] in
/-- Each coefficient is the sum of the corresponding actual mixed moments. -/
theorem variationPolynomial_coeff (μ : Measure X) (W : X → ℝ) (a : ι → X → ℝ) (d : ℕ) :
    (variationPolynomial μ W a).coeff d =
      ∑ S ∈ (Finset.univ : Finset (Finset ι)).filter (fun S => S.card = d),
        ∫ x, W x * ∏ i ∈ S, a i x ∂μ := by
  classical
  simp [variationPolynomial, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Finset.sum_filter, eq_comm]

omit [DecidableEq ι] in
/-- Exact integration of the product expansion; there is no asymptotic remainder assumption. -/
theorem tiltedExpectation_eq_eval (μ : Measure X) (W : X → ℝ) (a : ι → X → ℝ)
    (hint : ∀ S : Finset ι, Integrable (fun x => W x * ∏ i ∈ S, a i x) μ) (t : ℝ) :
    tiltedExpectation μ W a t = (variationPolynomial μ W a).eval t := by
  classical
  have hprod (x : X) :
      W x * ∏ i, (1 + t * a i x) =
        ∑ S : Finset ι, (W x * ∏ i ∈ S, a i x) * t^S.card := by
    rw [Finset.prod_one_add]
    simp only [Finset.powerset_univ, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro S _
    ring
  unfold tiltedExpectation
  simp_rw [hprod]
  rw [integral_finsetSum _ (fun S _ => (hint S).mul_const _)]
  simp [variationPolynomial, integral_mul_const, Polynomial.eval_finsetSum]

omit [DecidableEq ι] in
/-- The genuine first and second variation tests for the multiplicative integral. -/
theorem tiltedExpectation_stationarity (μ : Measure X) (W : X → ℝ) (a : ι → X → ℝ)
    (hint : ∀ S : Finset ι, Integrable (fun x => W x * ∏ i ∈ S, a i x) μ)
    (hmax : IsLocalMax (tiltedExpectation μ W a) 0) :
    (∑ S ∈ (Finset.univ : Finset (Finset ι)).filter (fun S => S.card = 1),
      ∫ x, W x * ∏ i ∈ S, a i x ∂μ) = 0 ∧
    (∑ S ∈ (Finset.univ : Finset (Finset ι)).filter (fun S => S.card = 2),
      ∫ x, W x * ∏ i ∈ S, a i x ∂μ) ≤ 0 := by
  have hpoly : IsLocalMax (variationPolynomial μ W a).eval 0 := by
    simpa only [show tiltedExpectation μ W a = (variationPolynomial μ W a).eval from
      funext (tiltedExpectation_eq_eval μ W a hint)] using hmax
  constructor
  · rw [← variationPolynomial_coeff]
    exact polynomial_coeff_one_eq_zero _ hpoly
  · rw [← variationPolynomial_coeff]
    exact polynomial_coeff_two_nonpos _ hpoly

omit [Fintype ι] [DecidableEq ι] in
/-- Bounded measurable kernels and perturbations satisfy all mixed-moment integrability requirements. -/
theorem integrable_mixedMoment_of_bounded (μ : Measure X) [IsFiniteMeasure μ]
    (W : X → ℝ) (a : ι → X → ℝ) (hW : Measurable W) (ha : ∀ i, Measurable (a i))
    {C M : ℝ} (hC : 0 ≤ C) (hWC : ∀ x, ‖W x‖ ≤ C) (haM : ∀ i x, ‖a i x‖ ≤ M)
    (S : Finset ι) : Integrable (fun x => W x * ∏ i ∈ S, a i x) μ := by
  apply (integrable_const (C * M^S.card)).mono'
  · exact (hW.mul (Finset.measurable_prod S fun i _ => ha i)).aestronglyMeasurable
  · exact ae_of_all _ fun x => by
      calc
        ‖W x * ∏ i ∈ S, a i x‖ = ‖W x‖ * ∏ i ∈ S, ‖a i x‖ := by
          rw [norm_mul, norm_prod]
        _ ≤ C * ∏ _i ∈ S, M := mul_le_mul (hWC x)
          (Finset.prod_le_prod₀ (fun i _ => norm_nonneg (a i x)) (fun i _ => haM i x))
          (Finset.prod_nonneg fun i _ => norm_nonneg (a i x)) hC
        _ = C * M^S.card := by rw [Finset.prod_const]

omit [DecidableEq ι] in
/-- The first and second variation conditions follow from a local maximum for every bounded
measurable multiplicative perturbation, with all integrability discharged. -/
theorem bounded_tiltedExpectation_stationarity (μ : Measure X) [IsFiniteMeasure μ]
    (W : X → ℝ) (a : ι → X → ℝ) (hW : Measurable W) (ha : ∀ i, Measurable (a i))
    {C M : ℝ} (hC : 0 ≤ C) (hWC : ∀ x, ‖W x‖ ≤ C) (haM : ∀ i x, ‖a i x‖ ≤ M)
    (hmax : IsLocalMax (tiltedExpectation μ W a) 0) :
    (∑ S ∈ (Finset.univ : Finset (Finset ι)).filter (fun S => S.card = 1),
      ∫ x, W x * ∏ i ∈ S, a i x ∂μ) = 0 ∧
    (∑ S ∈ (Finset.univ : Finset (Finset ι)).filter (fun S => S.card = 2),
      ∫ x, W x * ∏ i ∈ S, a i x ∂μ) ≤ 0 :=
  tiltedExpectation_stationarity μ W a
    (integrable_mixedMoment_of_bounded μ W a hW ha hC hWC haM) hmax

end SingletonTransfer.Structure.Stationarity
