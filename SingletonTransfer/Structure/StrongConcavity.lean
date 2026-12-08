module

public import SingletonTransfer.Transforms.PhiMaximizer
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# The quantitative curvature constant in the structure theorem

The constant is the finite minimum from the manuscript, not a compactness
witness.  The Bernstein basis sums to one, so the coefficient bound applies
on the closed interval, including both endpoints.  The resulting quadratic
gap applies to the actual objective and its actual stationary maximizer.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer

open scoped BigOperators Polynomial
open Polynomial Set

/-- The numerator of the negative second Bernstein difference. -/
def rootCurvatureCoefficient (q j : ℕ) : ℝ :=
  (rootBernsteinCoefficient q j : ℝ) * ((q : ℝ) - (j : ℝ) * (j + 1))

/-- The minimum in the manuscript, with uniformity written as `n + 2`. -/
def rootCurvatureMinimum (q n : ℕ) : ℝ :=
  (Finset.range (n + 1)).inf' (by simp) (rootCurvatureCoefficient q)

/-- The explicit uniform lower bound for minus the second derivative. -/
def rootStrongConcavityConstant (q n : ℕ) : ℝ :=
  ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) / (q : ℝ) ^ 2 *
    rootCurvatureMinimum q n

theorem rootCurvatureMinimum_le (q n j : ℕ) (hj : j ≤ n) :
    rootCurvatureMinimum q n ≤ rootCurvatureCoefficient q j := by
  exact Finset.inf'_le _ (Finset.mem_range.mpr (by omega))

theorem rootCurvatureMinimum_pos (q n : ℕ) (hq : n + 2 ≤ q)
    (hthreshold : n * (n + 1) < q) : 0 < rootCurvatureMinimum q n := by
  rw [rootCurvatureMinimum, Finset.lt_inf'_iff]
  intro j hj
  have hjn : j ≤ n := by simpa using Finset.mem_range.mp hj
  have hprod : j * (j + 1) < q :=
    (Nat.mul_le_mul hjn (Nat.add_le_add_right hjn 1)).trans_lt hthreshold
  have hc : (0 : ℝ) < rootBernsteinCoefficient q j := by
    exact_mod_cast rootBernsteinCoefficient_pos (by omega : 0 < q) (by omega : j ≤ q)
  exact mul_pos hc (sub_pos.mpr (by exact_mod_cast hprod))

theorem rootStrongConcavityConstant_pos (q n : ℕ) (hq : n + 2 ≤ q)
    (hthreshold : n * (n + 1) < q) : 0 < rootStrongConcavityConstant q n := by
  unfold rootStrongConcavityConstant
  have hqR : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  exact mul_pos (div_pos (mul_pos (by positivity) (by positivity)) (sq_pos_of_pos hqR))
    (rootCurvatureMinimum_pos q n hq hthreshold)

/-- A Bernstein convex combination is bounded by every common coefficient bound. -/
theorem eval_weightedBernsteinPolynomial_le (n : ℕ) (a : ℕ → ℝ) (M : ℝ)
    (ha : ∀ j ≤ n, a j ≤ M) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (weightedBernsteinPolynomial n a).eval s ≤ M := by
  have hsum : (∑ j ∈ Finset.range (n + 1),
      (bernsteinPolynomial ℝ n j).eval s) = 1 := by
    simpa only [eval_finsetSum, eval_one] using
      congrArg (fun p : ℝ[X] => p.eval s) (bernsteinPolynomial.sum (R := ℝ) n)
  rw [weightedBernsteinPolynomial, eval_finsetSum]
  simp only [eval_mul, eval_C]
  calc
    _ ≤ ∑ j ∈ Finset.range (n + 1), M * (bernsteinPolynomial ℝ n j).eval s := by
      apply Finset.sum_le_sum
      intro j hj
      exact mul_le_mul_of_nonneg_right (ha j (by simpa using Finset.mem_range.mp hj))
        (eval_bernsteinPolynomial_nonneg n j hs)
    _ = M := by rw [← Finset.mul_sum, hsum, mul_one]

/-- The closed-interval second derivative bound with the paper's constant. -/
theorem deriv_deriv_bernstein_le_neg_constant (q n : ℕ) (hq : n + 2 ≤ q)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    deriv (deriv (bernstein q (n + 2))) s ≤ -rootStrongConcavityConstant q n := by
  have hqpos : 0 < q := by omega
  have hqR : (0 : ℝ) < q := by exact_mod_cast hqpos
  have hc (j : ℕ) (hj : j ≤ n) :
      ((rootBernsteinCoefficient q (j + 2) -
        2 * rootBernsteinCoefficient q (j + 1) + rootBernsteinCoefficient q j : ℚ) : ℝ)
        ≤ -rootCurvatureMinimum q n / (q : ℝ)^2 := by
    rw [rootBernsteinCoefficient_secondDifference hqpos (by omega : j + 1 ≤ q)]
    push_cast
    have hmin := rootCurvatureMinimum_le q n j hj
    unfold rootCurvatureCoefficient at hmin
    apply (le_div_iff₀ (sq_pos_of_pos hqR)).mpr
    field_simp
    nlinarith only [hmin]
  rw [deriv_deriv_bernstein, derivative_twice_rootBernsteinPolynomial]
  simp only [map_mul, aeval_C, map_add, map_natCast, map_ofNat]
  rw [aeval_def, eval₂_eq_eval_map, map_weightedBernsteinPolynomial]
  have he := eval_weightedBernsteinPolynomial_le n
    (fun j => ((rootBernsteinCoefficient q (j + 2) -
      2 * rootBernsteinCoefficient q (j + 1) + rootBernsteinCoefficient q j : ℚ) : ℝ))
    (-rootCurvatureMinimum q n / (q : ℝ)^2) hc hs
  have hm := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left he (show (0 : ℝ) ≤ n + 1 by positivity))
    (show (0 : ℝ) ≤ n + 2 by positivity)
  convert hm using 1 <;> norm_num [rootStrongConcavityConstant]
  all_goals ring

/-- Exact second derivative of the objective, in a form suitable for curvature estimates. -/
theorem hasDerivAt_phiObjectiveSlope (q n : ℕ) (a s : ℝ) :
    HasDerivAt (phiObjectiveSlope q (n + 2) a)
      (deriv (deriv (bernstein q (n + 2))) s -
        ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * (1 - a) * (1 - s)^n) s := by
  have hB : HasDerivAt (deriv (bernstein q (n + 2)))
      (deriv (deriv (bernstein q (n + 2))) s) s := by
    rw [deriv_deriv_bernstein]
    convert (rootBernsteinPolynomial q (n + 2)).derivative.hasDerivAt_aeval s using 1
    exact funext (deriv_bernstein q (n + 2))
  convert hB.add ((((hasDerivAt_id s).const_sub 1).pow (n + 1)).const_mul
    (((n + 2 : ℕ) : ℝ) * (1 - a))) using 1
  · ext x
    simp only [phiObjectiveSlope, show n + 2 - 1 = n + 1 by omega, Pi.add_apply,
      Pi.pow_apply, id_eq]
  · simp only [id_eq, Nat.add_sub_cancel]
    ring

/-- Adding the centered curvature quadratic makes a twice differentiable function concave. -/
theorem concaveOn_add_centered_quadratic {f f' f'' : ℝ → ℝ} {c center : ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : ∀ x, HasDerivAt f' (f'' x) x)
    (hbound : ∀ x ∈ Icc (0 : ℝ) 1, f'' x ≤ -c) :
    ConcaveOn ℝ (Icc (0 : ℝ) 1) (fun x => f x + c / 2 * (x - center)^2) := by
  let g' : ℝ → ℝ := fun x => f' x + c * (x - center)
  have hg (x : ℝ) : HasDerivAt (fun x => f x + c / 2 * (x - center)^2) (g' x) x := by
    convert (hf x).add ((((hasDerivAt_id x).sub_const center).pow 2).const_mul (c / 2)) using 1
    · rfl
    · dsimp [g']
      ring
  have hg' (x : ℝ) : HasDerivAt g' (f'' x + c) x := by
    convert (hf' x).add (((hasDerivAt_id x).sub_const center).const_mul c) using 1
    · rfl
    · simp only [mul_one]
  exact concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _)
    (fun x _ => (hg x).continuousAt.continuousWithinAt)
    (fun x _ => (hg x).hasDerivWithinAt)
    (fun x _ => (hg' x).hasDerivWithinAt)
    (fun x hx => by have := hbound x (interior_subset hx); linarith)

/-- Stationarity and a uniform second derivative bound give an exact quadratic gap. -/
theorem quadratic_gap_of_second_derivative {f f' f'' : ℝ → ℝ} {c center x : ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : ∀ x, HasDerivAt f' (f'' x) x)
    (hbound : ∀ x ∈ Icc (0 : ℝ) 1, f'' x ≤ -c)
    (hcenter : center ∈ Icc (0 : ℝ) 1) (hzero : f' center = 0)
    (hx : x ∈ Icc (0 : ℝ) 1) :
    c / 2 * (x - center)^2 ≤ f center - f x := by
  let g : ℝ → ℝ := fun y => f y + c / 2 * (y - center)^2
  have hc : ConcaveOn ℝ (Icc (0 : ℝ) 1) g :=
    concaveOn_add_centered_quadratic hf hf' hbound
  have hg : HasDerivAt g 0 center := by
    convert (hf center).add
      ((((hasDerivAt_id center).sub_const center).pow 2).const_mul (c / 2)) using 1
    · rfl
    · simp [hzero]
  have hmax : g x ≤ g center := by
    rcases lt_trichotomy x center with hlt | rfl | hgt
    · have h := hc.le_slope_of_hasDerivAt hx hcenter hlt hg
      rw [slope_def_field] at h
      have := (le_div_iff₀ (sub_pos.mpr hlt)).mp h
      linarith
    · exact le_rfl
    · have h := hc.slope_le_of_hasDerivAt hcenter hx hgt hg
      rw [slope_def_field] at h
      have := (div_le_iff₀ (sub_pos.mpr hgt)).mp h
      linarith
  dsimp [g] at hmax
  nlinarith only [hmax]

/-- Quantitative mass stability for the actual maximizer, in every uniformity. -/
theorem phi_quadratic_gap (q n : ℕ) (hq : n + 2 ≤ q)
    (hthreshold : n * (n + 1) < q) {a center x : ℝ} (ha : a ≤ 1)
    (hcenter : center ∈ Icc (0 : ℝ) 1)
    (hzero : phiObjectiveSlope q (n + 2) a center = 0)
    (hx : x ∈ Icc (0 : ℝ) 1) :
    rootStrongConcavityConstant q n / 2 * (x - center)^2 ≤
      phi q (n + 2) a - phiObjective q (n + 2) a x := by
  rw [phi_eq_at_stationarity q n hq hthreshold ha hcenter hzero]
  apply quadratic_gap_of_second_derivative
    (hasDerivAt_phiObjective q (n + 2) a) (hasDerivAt_phiObjectiveSlope q n a) _ hcenter hzero hx
  intro y hy
  have hB := deriv_deriv_bernstein_le_neg_constant q n hq hy
  have hsub : 0 ≤ ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) *
      (1 - a) * (1 - y)^n := by
    exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (sub_nonneg.mpr ha)) (pow_nonneg (sub_nonneg.mpr hy.2) _)
  linarith

/-- A near-maximal objective quantitatively fixes the total root mass. -/
theorem phi_near_max_mass_sq (q n : ℕ) (hq : n + 2 ≤ q)
    (hthreshold : n * (n + 1) < q) {a center x ε : ℝ} (ha : a ≤ 1)
    (hcenter : center ∈ Icc (0 : ℝ) 1)
    (hzero : phiObjectiveSlope q (n + 2) a center = 0)
    (hx : x ∈ Icc (0 : ℝ) 1)
    (hnear : phi q (n + 2) a - phiObjective q (n + 2) a x ≤ ε) :
    (x - center)^2 ≤ 2 * ε / rootStrongConcavityConstant q n := by
  have hc := rootStrongConcavityConstant_pos q n hq hthreshold
  have hgap := (phi_quadratic_gap q n hq hthreshold ha hcenter hzero hx).trans hnear
  apply (le_div_iff₀ hc).mpr
  nlinarith only [hgap]

end SingletonTransfer
