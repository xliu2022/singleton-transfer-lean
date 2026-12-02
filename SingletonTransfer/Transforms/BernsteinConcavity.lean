module

public import SingletonTransfer.Transforms.BernsteinDifferences
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Convex.Deriv

/-!
# Strict concavity of the actual root Bernstein polynomial

The rational second-difference identity is evaluated on nonnegative
Bernstein basis terms. The strict negative constant term already forces
strict negativity of the second derivative on [0,1).
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer

open scoped BigOperators Polynomial
open Polynomial Set

/-- Each real Bernstein basis function is nonnegative on the unit interval. -/
theorem eval_bernsteinPolynomial_nonneg (n j : ℕ) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : 0 ≤ (bernsteinPolynomial ℝ n j).eval s := by
  simp only [bernsteinPolynomial, eval_mul, eval_natCast, eval_pow, eval_X,
    eval_sub, eval_one]
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hs.1 _))
    (pow_nonneg (sub_nonneg.mpr hs.2) _)

/-- Negative coefficients give strict negativity before the right endpoint. -/
theorem eval_weightedBernsteinPolynomial_neg (n : ℕ) (a : ℕ → ℝ)
    (ha : ∀ j ≤ n, a j < 0) {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    (weightedBernsteinPolynomial n a).eval s < 0 := by
  rw [weightedBernsteinPolynomial, eval_finsetSum]
  simp only [eval_mul, eval_C]
  calc
    _ < ∑ _j ∈ Finset.range (n + 1), (0 : ℝ) := by
      apply Finset.sum_lt_sum
      · intro j hj
        exact mul_nonpos_of_nonpos_of_nonneg (ha j (by simpa using Finset.mem_range.mp hj)).le
          (eval_bernsteinPolynomial_nonneg n j ⟨hs.1, hs.2.le⟩)
      · refine ⟨0, by simp, ?_⟩
        simp only [bernsteinPolynomial, Nat.choose_zero_right, Nat.cast_one, pow_zero,
          one_mul, Nat.sub_zero, eval_pow, eval_sub, eval_one, eval_X]
        exact mul_neg_of_neg_of_pos (ha 0 (Nat.zero_le _))
          (pow_pos (sub_pos.mpr hs.2) _)
    _ = 0 := by simp

/-- Two differentiations take the actual second coefficient differences. -/
theorem derivative_twice_rootBernsteinPolynomial (q n : ℕ) :
    (rootBernsteinPolynomial q (n + 2)).derivative.derivative =
      C (n + 2 : ℚ) * (C (n + 1 : ℚ) * weightedBernsteinPolynomial n
        (fun j => rootBernsteinCoefficient q (j + 2) -
          2 * rootBernsteinCoefficient q (j + 1) + rootBernsteinCoefficient q j)) := by
  rw [show n + 2 = (n + 1) + 1 by omega, rootBernsteinPolynomial,
    derivative_weightedBernsteinPolynomial_succ, derivative_C_mul,
    derivative_weightedBernsteinPolynomial_succ]
  simp only [Nat.cast_add, Nat.cast_one]
  rw [show (n : ℚ) + 1 + 1 = n + 2 by ring]
  congr 2
  apply congrArg (weightedBernsteinPolynomial n)
  funext j
  rw [show j + 1 + 1 = j + 2 by omega]
  ring

/-- The analytic first derivative is evaluation of the rational derivative. -/
theorem hasDerivAt_bernstein (q k : ℕ) (s : ℝ) :
    HasDerivAt (bernstein q k)
      (aeval s (rootBernsteinPolynomial q k).derivative) s := by
  simpa only [aeval_rootBernsteinPolynomial] using
    (rootBernsteinPolynomial q k).hasDerivAt_aeval s

theorem deriv_bernstein (q k : ℕ) (s : ℝ) :
    deriv (bernstein q k) s = aeval s (rootBernsteinPolynomial q k).derivative :=
  (hasDerivAt_bernstein q k s).deriv

theorem deriv_deriv_bernstein (q k : ℕ) (s : ℝ) :
    deriv (deriv (bernstein q k)) s =
      aeval s (rootBernsteinPolynomial q k).derivative.derivative := by
  have h : deriv (bernstein q k) = fun t => aeval t (rootBernsteinPolynomial q k).derivative :=
    funext (deriv_bernstein q k)
  rw [h]
  exact (rootBernsteinPolynomial q k).derivative.deriv_aeval

/-- The paper's strict second-difference threshold makes B'' negative. -/
theorem deriv_deriv_bernstein_neg (q n : ℕ)
    (hq : n + 2 ≤ q) (hthreshold : n * (n + 1) < q)
    {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    deriv (deriv (bernstein q (n + 2))) s < 0 := by
  have hqpos : 0 < q := by omega
  rw [deriv_deriv_bernstein, derivative_twice_rootBernsteinPolynomial]
  simp only [map_mul, aeval_C, map_add, map_natCast, map_ofNat]
  apply mul_neg_of_pos_of_neg (by positivity)
  apply mul_neg_of_pos_of_neg (by positivity)
  rw [aeval_def, eval₂_eq_eval_map, map_weightedBernsteinPolynomial]
  apply eval_weightedBernsteinPolynomial_neg n _ _ hs
  intro j hj
  have hjq : j * (j + 1) < q :=
    (Nat.mul_le_mul hj (Nat.add_le_add_right hj 1)).trans_lt hthreshold
  have h := rootBernsteinCoefficient_secondDifference_neg hqpos (by omega) hjq
  change ((rootBernsteinCoefficient q (j + 2) -
    2 * rootBernsteinCoefficient q (j + 1) + rootBernsteinCoefficient q j : ℚ) : ℝ) < 0
  exact_mod_cast h

/-- Strict concavity holds for the original analytic definition on [0,1]. -/
theorem strictConcaveOn_bernstein (q n : ℕ)
    (hq : n + 2 ≤ q) (hthreshold : n * (n + 1) < q) :
    StrictConcaveOn ℝ (Icc (0 : ℝ) 1) (bernstein q (n + 2)) := by
  apply strictConcaveOn_of_deriv2_neg (convex_Icc _ _)
    (continuous_bernstein q (n + 2)).continuousOn
  intro s hs
  rw [interior_Icc] at hs
  exact deriv_deriv_bernstein_neg q n hq hthreshold ⟨hs.1.le, hs.2⟩

end SingletonTransfer
