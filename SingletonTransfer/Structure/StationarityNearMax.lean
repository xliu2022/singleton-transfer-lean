module

public import SingletonTransfer.Structure.StationarityVariations
public import Mathlib.Topology.Sequences

/-!
# Dimension-independent near-stationarity of genuine finite variations

Bounded mixed moments lie in a fixed finite compact cube, irrespective of
the underlying probability space.  If all admissible variations are
bounded by `β` while the original expectation tends to `β`, the first
coefficient tends to zero and the positive part of the second coefficient
tends to zero.  Exact extremality of each finite object is not assumed.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.Stationarity

open MeasureTheory Polynomial Filter Set
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- A continuous observable converges to its common value on the limiting
level set of another observable, inside a genuine compact parameter set. -/
theorem tendsto_of_compact_level {X : Type*} [TopologicalSpace X]
    {K : Set X} (hK : IsCompact K) (f g : X → ℝ) (hf : Continuous f) (hg : Continuous g)
    {a b : ℝ} (hlevel : ∀ x ∈ K, f x = a → g x = b)
    {x : ℕ → X} (hx : ∀ j, x j ∈ K)
    (hlim : Tendsto (fun j => f (x j)) atTop (nhds a)) :
    Tendsto (fun j => g (x j)) atTop (nhds b) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let B : Set X := K ∩ {y | ε ≤ dist (g y) b}
  have hB : IsCompact B := hK.inter_right
    (isClosed_le continuous_const (hg.dist continuous_const))
  have hclosed : IsClosed (f '' B) := (hB.image hf).isClosed
  have ha : a ∉ f '' B := by
    rintro ⟨y, ⟨hyK, hy⟩, hya⟩
    change ε ≤ dist (g y) b at hy
    rw [hlevel y hyK hya, dist_self] at hy
    exact (not_le.mpr hε) hy
  filter_upwards [hlim.eventually (hclosed.isOpen_compl.mem_nhds ha)] with j hj
  apply lt_of_not_ge
  intro hbad
  exact hj ⟨x j, ⟨hx j, hbad⟩, rfl⟩

variable (ι : Type*) [Fintype ι]

/-- Actual bounded moments can be recorded without recording their varying
probability spaces. -/
abbrev MomentProfile := Finset ι → Icc (-1 : ℝ) 1

variable {ι}

def momentPolynomial (c : MomentProfile ι) : ℝ[X] :=
  ∑ S : Finset ι, C (c S : ℝ) * Polynomial.X ^ S.card

def momentEval (c : MomentProfile ι) (t : ℝ) : ℝ :=
  ∑ S : Finset ι, (c S : ℝ) * t ^ S.card

def momentCoefficient (c : MomentProfile ι) (d : ℕ) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset (Finset ι)).filter (fun S => S.card = d), (c S : ℝ)

theorem momentPolynomial_coeff (c : MomentProfile ι) (d : ℕ) :
    (momentPolynomial c).coeff d = momentCoefficient c d := by
  simp [momentPolynomial, momentCoefficient, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, Finset.sum_filter, eq_comm]

theorem momentEval_eq_eval (c : MomentProfile ι) (t : ℝ) :
    momentEval c t = (momentPolynomial c).eval t := by
  simp [momentEval, momentPolynomial, Polynomial.eval_finsetSum]

theorem momentEval_zero (c : MomentProfile ι) : momentEval c 0 = (c ∅ : ℝ) := by
  rw [momentEval, Finset.sum_eq_single ∅]
  · simp
  · intro S _ hS
    rw [zero_pow (Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hS)), mul_zero]
  · simp

theorem continuous_momentEval (t : ℝ) : Continuous (fun c : MomentProfile ι => momentEval c t) := by
  unfold momentEval
  fun_prop

theorem continuous_momentCoefficient (d : ℕ) :
    Continuous (fun c : MomentProfile ι => momentCoefficient c d) := by
  unfold momentCoefficient
  fun_prop

/-- A bounded variation attaining its common upper bound has the genuine
first and second coefficient conditions. -/
theorem moment_coefficients_of_max (c : MomentProfile ι) (β : ℝ)
    (hbound : ∀ t : ℝ, |t| ≤ 1 → momentEval c t ≤ β) (hbase : (c ∅ : ℝ) = β) :
    momentCoefficient c 1 = 0 ∧ momentCoefficient c 2 ≤ 0 := by
  have hmax : IsLocalMax (momentPolynomial c).eval 0 := by
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1)] with t ht
    rw [← momentEval_eq_eval, ← momentEval_eq_eval, momentEval_zero, hbase]
    exact hbound t (by simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero] using ht)
  exact ⟨(momentPolynomial_coeff c 1) ▸ polynomial_coeff_one_eq_zero _ hmax,
    (momentPolynomial_coeff c 2) ▸ polynomial_coeff_two_nonpos _ hmax⟩

/-- Near-maximal bounded product variations satisfy asymptotic first and
second variation tests, even when the probability spaces and tests vary. -/
theorem tendsto_momentCoefficients_of_near_max (c : ℕ → MomentProfile ι) (β : ℝ)
    (hbound : ∀ j t, |t| ≤ 1 → momentEval (c j) t ≤ β)
    (hbase : Tendsto (fun j => (c j ∅ : ℝ)) atTop (nhds β)) :
    Tendsto (fun j => momentCoefficient (c j) 1) atTop (nhds 0) ∧
      Tendsto (fun j => max (momentCoefficient (c j) 2) 0) atTop (nhds 0) := by
  let K : Set (MomentProfile ι) := {a | ∀ t : ℝ, |t| ≤ 1 → momentEval a t ≤ β}
  have hKclosed : IsClosed K := by
    simp only [K, ofPred_forall]
    exact isClosed_iInter fun t => isClosed_iInter fun _ht =>
      isClosed_le (continuous_momentEval t) continuous_const
  have hK : IsCompact K := hKclosed.isCompact
  have hc (j : ℕ) : c j ∈ K := hbound j
  have hbasecont : Continuous (fun a : MomentProfile ι => (a ∅ : ℝ)) :=
    continuous_subtype_val.comp (continuous_apply ∅)
  constructor
  · exact tendsto_of_compact_level hK _ _ hbasecont (continuous_momentCoefficient 1)
      (fun a ha he => (moment_coefficients_of_max a β ha he).1) hc hbase
  · exact tendsto_of_compact_level hK _ _ hbasecont
      ((continuous_momentCoefficient 2).max continuous_const)
      (fun a ha he => max_eq_right (moment_coefficients_of_max a β ha he).2) hc hbase

omit [Fintype ι] in
theorem norm_integral_mixedMoment_le_one {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (W : X → ℝ) (a : ι → X → ℝ)
    (hW : ∀ x, ‖W x‖ ≤ 1) (ha : ∀ i x, ‖a i x‖ ≤ 1) (S : Finset ι) :
    ‖∫ x, W x * ∏ i ∈ S, a i x ∂μ‖ ≤ 1 := by
  have hp (x : X) : ‖W x * ∏ i ∈ S, a i x‖ ≤ (1 : ℝ) := by
    rw [norm_mul, norm_prod]
    have hh : (∏ i ∈ S, ‖a i x‖) ≤ (1 : ℝ) :=
      Finset.prod_le_one₀ (fun i _ => norm_nonneg (a i x)) (fun i _ => ha i x)
    exact (mul_le_mul (hW x) hh (Finset.prod_nonneg fun i _ => norm_nonneg (a i x))
      (by norm_num : (0 : ℝ) ≤ 1)).trans_eq (one_mul 1)
  simpa only [probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const (ae_of_all μ hp)

/-- This profile consists of the actual integrated mixed moments. -/
def integralMomentProfile {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (W : X → ℝ) (a : ι → X → ℝ)
    (hW : ∀ x, ‖W x‖ ≤ 1) (ha : ∀ i x, ‖a i x‖ ≤ 1) : MomentProfile ι :=
  fun S => ⟨∫ x, W x * ∏ i ∈ S, a i x ∂μ,
    abs_le.mp (norm_integral_mixedMoment_le_one μ W a hW ha S)⟩

omit [Fintype ι] in
theorem integralMomentProfile_empty {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (W : X → ℝ) (a : ι → X → ℝ)
    (hW : ∀ x, ‖W x‖ ≤ 1) (ha : ∀ i x, ‖a i x‖ ≤ 1) :
    (integralMomentProfile μ W a hW ha ∅ : ℝ) = ∫ x, W x ∂μ := by
  simp only [integralMomentProfile, Finset.prod_empty, mul_one]

theorem integralMomentProfile_eval {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (W : X → ℝ) (a : ι → X → ℝ)
    (hW : ∀ x, ‖W x‖ ≤ 1) (ha : ∀ i x, ‖a i x‖ ≤ 1)
    (hWm : Measurable W) (ham : ∀ i, Measurable (a i)) (t : ℝ) :
    momentEval (integralMomentProfile μ W a hW ha) t = tiltedExpectation μ W a t := by
  rw [momentEval_eq_eval]
  change (variationPolynomial μ W a).eval t = _
  exact (tiltedExpectation_eq_eval μ W a
    (integrable_mixedMoment_of_bounded μ W a hWm ham (C := 1) (M := 1)
      (by norm_num) hW ha) t).symm

/-- The asymptotic variation theorem for actual bounded integrals on
arbitrary changing probability spaces. -/
theorem bounded_tiltedExpectation_near_stationarity
    (X : ℕ → Type*) [∀ j, MeasurableSpace (X j)]
    (μ : ∀ j, Measure (X j)) [∀ j, IsProbabilityMeasure (μ j)]
    (W : ∀ j, X j → ℝ) (a : ∀ j, ι → X j → ℝ)
    (hWm : ∀ j, Measurable (W j)) (ham : ∀ j i, Measurable (a j i))
    (hW : ∀ j x, ‖W j x‖ ≤ 1) (ha : ∀ j i x, ‖a j i x‖ ≤ 1)
    (β : ℝ) (hbound : ∀ j t, |t| ≤ 1 → tiltedExpectation (μ j) (W j) (a j) t ≤ β)
    (hbase : Tendsto (fun j => ∫ x, W j x ∂μ j) atTop (nhds β)) :
    Tendsto (fun j =>
      ∑ S ∈ (Finset.univ : Finset (Finset ι)).filter (fun S => S.card = 1),
        ∫ x, W j x * ∏ i ∈ S, a j i x ∂μ j) atTop (nhds 0) ∧
    Tendsto (fun j => max
      (∑ S ∈ (Finset.univ : Finset (Finset ι)).filter (fun S => S.card = 2),
        ∫ x, W j x * ∏ i ∈ S, a j i x ∂μ j) 0) atTop (nhds 0) := by
  let c j := integralMomentProfile (μ j) (W j) (a j) (hW j) (ha j)
  apply tendsto_momentCoefficients_of_near_max c β
  · intro j t ht
    rw [integralMomentProfile_eval (μ j) (W j) (a j) (hW j) (ha j) (hWm j) (ham j)]
    exact hbound j t ht
  · simpa only [c, integralMomentProfile_empty] using hbase

end SingletonTransfer.Structure.Stationarity
