module

public import SingletonTransfer.Transforms.BernsteinPolynomial
public import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Coefficient differences and rational degree bounds

The first and second differences of (q)_j/q^j are exact rational
identities. Their signs give the endpoint derivatives and strict
concavity used to invert the scalar transformation.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer

open scoped BigOperators Polynomial
open Polynomial

section Weighted

variable {R S : Type*} [CommRing R] [CommRing S]

theorem map_weightedBernsteinPolynomial (f : R →+* S) (n : ℕ) (a : ℕ → R) :
    (weightedBernsteinPolynomial n a).map f =
      weightedBernsteinPolynomial n (fun j => f (a j)) := by
  simp only [weightedBernsteinPolynomial, Polynomial.map_sum, Polynomial.map_mul,
    Polynomial.map_C, bernsteinPolynomial.map]

/-- Each Bernstein term has degree at most its ambient degree. -/
theorem natDegree_bernsteinPolynomial_le (n j : ℕ) :
    (bernsteinPolynomial R n j).natDegree ≤ n := by
  by_cases hj : j ≤ n
  · have hbase : (1 - X : R[X]).natDegree ≤ 1 :=
      natDegree_sub_le_of_le (show (1 : R[X]).natDegree ≤ 1 by simp) natDegree_X_le
    have hleft : ((n.choose j : R[X]) * X ^ j).natDegree ≤ j := by
      simpa only [natDegree_natCast, zero_add, mul_one] using
        (natDegree_mul_le_of_le (natDegree_natCast (n.choose j)).le
          (natDegree_pow_le_of_le j natDegree_X_le))
    have hright : ((1 - X : R[X]) ^ (n - j)).natDegree ≤ n - j := by
      simpa only [mul_one] using natDegree_pow_le_of_le (n - j) hbase
    exact (natDegree_mul_le_of_le hleft hright).trans (by omega)
  · rw [bernsteinPolynomial.eq_zero_of_lt R (lt_of_not_ge hj)]
    simp

/-- The full rational polynomial has no hidden high-degree terms. -/
theorem natDegree_weightedBernsteinPolynomial_le (n : ℕ) (a : ℕ → R) :
    (weightedBernsteinPolynomial n a).natDegree ≤ n := by
  apply natDegree_sum_le_of_forall_le
  intro j _
  exact (natDegree_C_mul_le _ _).trans (natDegree_bernsteinPolynomial_le n j)

end Weighted

@[simp] theorem rootBernsteinCoefficient_zero (q : ℕ) :
    rootBernsteinCoefficient q 0 = 1 := by simp [rootBernsteinCoefficient]

@[simp] theorem rootBernsteinCoefficient_one (q : ℕ) (hq : 0 < q) :
    rootBernsteinCoefficient q 1 = 1 := by
  simp [rootBernsteinCoefficient, ne_of_gt (Nat.cast_pos.mpr hq : (0 : ℚ) < q)]

theorem rootBernsteinCoefficient_pos {q j : ℕ} (hq : 0 < q) (hj : j ≤ q) :
    0 < rootBernsteinCoefficient q j := by
  unfold rootBernsteinCoefficient
  exact div_pos (Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hj))
    (pow_pos (Nat.cast_pos.mpr hq) j)

/-- The exact first-ratio recurrence for the actual falling factorial. -/
theorem rootBernsteinCoefficient_succ {q j : ℕ} (hq : 0 < q) (hj : j ≤ q) :
    rootBernsteinCoefficient q (j + 1) =
      rootBernsteinCoefficient q j * ((q : ℚ) - j) / q := by
  have hqQ : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  simp only [rootBernsteinCoefficient, Nat.descFactorial_succ, Nat.cast_mul,
    Nat.cast_sub hj, pow_succ]
  field_simp

/-- The actual second difference appearing in B'' has this rational form. -/
theorem rootBernsteinCoefficient_secondDifference {q j : ℕ}
    (hq : 0 < q) (hj : j + 1 ≤ q) :
    rootBernsteinCoefficient q (j + 2) - 2 * rootBernsteinCoefficient q (j + 1) +
        rootBernsteinCoefficient q j =
      rootBernsteinCoefficient q j *
        (((j : ℚ) * (j + 1) - q) / (q : ℚ) ^ 2) := by
  have hqQ : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  rw [show j + 2 = (j + 1) + 1 by omega, rootBernsteinCoefficient_succ hq hj,
    rootBernsteinCoefficient_succ hq (by omega : j ≤ q)]
  push_cast
  field_simp
  ring

theorem rootBernsteinCoefficient_secondDifference_neg {q j : ℕ}
    (hq : 0 < q) (hj : j + 1 ≤ q) (hjq : j * (j + 1) < q) :
    rootBernsteinCoefficient q (j + 2) - 2 * rootBernsteinCoefficient q (j + 1) +
      rootBernsteinCoefficient q j < 0 := by
  rw [rootBernsteinCoefficient_secondDifference hq hj]
  apply mul_neg_of_pos_of_neg (rootBernsteinCoefficient_pos hq (by omega))
  apply div_neg_of_neg_of_pos
  · have h : (j : ℚ) * (j + 1) < q := by exact_mod_cast hjq
    exact sub_neg.mpr h
  · exact pow_pos (Nat.cast_pos.mpr hq) 2

theorem natDegree_rootBernsteinPolynomial_le (q k : ℕ) :
    (rootBernsteinPolynomial q k).natDegree ≤ k :=
  natDegree_weightedBernsteinPolynomial_le k _

/-- The constant first derivative vanishes because the first two
Bernstein coefficients are both one. -/
theorem derivative_rootBernsteinPolynomial_zero (q k : ℕ) (hq : 0 < q) :
    ((rootBernsteinPolynomial q k).derivative).eval 0 = 0 := by
  cases k with
  | zero => simp [rootBernsteinPolynomial, weightedBernsteinPolynomial, bernsteinPolynomial]
  | succ n =>
    rw [rootBernsteinPolynomial, derivative_weightedBernsteinPolynomial_succ]
    simp [rootBernsteinCoefficient_one q hq]

end SingletonTransfer
