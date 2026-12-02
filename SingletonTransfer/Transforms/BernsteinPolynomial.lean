module

public import SingletonTransfer.Transforms.Phi
public import Mathlib.RingTheory.Polynomial.Bernstein
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Tactic.LinearCombination

/-!
# Exact polynomial representatives of the scalar transformation

The Bernstein objective is represented over the rational numbers. Its
derivative is the lower-degree Bernstein polynomial of consecutive
coefficient differences. These identities supply the actual polynomial
equations used for the inverse and the algebraic-degree bounds.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer

open scoped BigOperators Polynomial
open Polynomial

section Weighted

variable {R : Type*} [CommRing R]

/-- A Bernstein polynomial with an arbitrary coefficient sequence. -/
def weightedBernsteinPolynomial (n : ℕ) (a : ℕ → R) : R[X] :=
  ∑ j ∈ Finset.range (n + 1), C (a j) * bernsteinPolynomial R n j

@[simp] theorem weightedBernsteinPolynomial_eval_zero (n : ℕ) (a : ℕ → R) :
    (weightedBernsteinPolynomial n a).eval 0 = a 0 := by
  simp [weightedBernsteinPolynomial, eval_finsetSum, bernsteinPolynomial.eval_at_0]

@[simp] theorem weightedBernsteinPolynomial_eval_one (n : ℕ) (a : ℕ → R) :
    (weightedBernsteinPolynomial n a).eval 1 = a n := by
  simp [weightedBernsteinPolynomial, eval_finsetSum, bernsteinPolynomial.eval_at_1]

/-- Differentiation takes consecutive differences of Bernstein coefficients. -/
theorem derivative_weightedBernsteinPolynomial_succ (n : ℕ) (a : ℕ → R) :
    (weightedBernsteinPolynomial (n + 1) a).derivative =
      C (n + 1 : R) * weightedBernsteinPolynomial n (fun j => a (j + 1) - a j) := by
  have hshift :
      (∑ j ∈ Finset.range (n + 1), C (a (j + 1)) * bernsteinPolynomial R n (j + 1)) +
        C (a 0) * bernsteinPolynomial R n 0 =
      ∑ j ∈ Finset.range (n + 1), C (a j) * bernsteinPolynomial R n j := by
    rw [← Finset.sum_range_succ' (fun j => C (a j) * bernsteinPolynomial R n j)]
    rw [Finset.sum_range_succ, bernsteinPolynomial.eq_zero_of_lt R (Nat.lt_succ_self n)]
    ring
  unfold weightedBernsteinPolynomial
  rw [Finset.sum_range_succ']
  simp only [derivative_add, derivative_sum, derivative_C_mul,
    bernsteinPolynomial.derivative_succ_aux, bernsteinPolynomial.derivative_zero,
    Nat.add_sub_cancel]
  simp_rw [map_sub, mul_sub]
  rw [Finset.sum_sub_distrib]
  have hfactor (f : ℕ → R[X]) :
      (∑ j ∈ Finset.range (n + 1), C (a (j + 1)) * ((↑n + 1) * f j)) =
        (↑n + 1) * ∑ j ∈ Finset.range (n + 1), C (a (j + 1)) * f j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hfactor, hfactor]
  simp only [sub_mul, Finset.sum_sub_distrib, Nat.cast_add, Nat.cast_one,
    map_add, map_natCast, map_one]
  have hshift' := congrArg (fun p : R[X] => (↑n + 1) * p) hshift
  linear_combination -hshift'

end Weighted

/-- The exact rational coefficient (q)_j/q^j. -/
def rootBernsteinCoefficient (q j : ℕ) : ℚ :=
  (Nat.descFactorial q j : ℚ) / (q : ℚ) ^ j

/-- The rational polynomial whose real value is B_{q,k}. -/
def rootBernsteinPolynomial (q k : ℕ) : ℚ[X] :=
  weightedBernsteinPolynomial k (rootBernsteinCoefficient q)

/-- Evaluation of the rational polynomial is the original analytic definition. -/
theorem aeval_rootBernsteinPolynomial (q k : ℕ) (s : ℝ) :
    aeval s (rootBernsteinPolynomial q k) = bernstein q k s := by
  simp only [rootBernsteinPolynomial, weightedBernsteinPolynomial,
    rootBernsteinCoefficient, bernsteinPolynomial, map_sum, map_mul,
    map_pow, map_sub, map_one, aeval_C, aeval_X, map_natCast, map_div₀, bernstein]
  apply Finset.sum_congr rfl
  intro j _
  ring

end SingletonTransfer
