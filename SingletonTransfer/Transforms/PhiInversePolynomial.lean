module

public import SingletonTransfer.Transforms.PhiMaximizer

/-! The degree-reduced polynomial that parametrizes the inverse of Phi. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer

open Polynomial Set

/-- The leading term of a degree at most k polynomial cancels in this expression. -/
def degreeReducingPolynomial (k : ℕ) (p : ℚ[X]) : ℚ[X] :=
  p + C (1 / (k : ℚ)) * ((1 - X) * p.derivative)

theorem natDegree_degreeReducingPolynomial {k : ℕ} (hk : 0 < k)
    (p : ℚ[X]) (hp : p.natDegree ≤ k) :
    (degreeReducingPolynomial k p).natDegree ≤ k-1 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro m hm
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  have hkl : k ≤ l+1 := by omega
  have hnext : p.coeff (l+1+1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hkQ : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
  simp only [degreeReducingPolynomial, coeff_add, coeff_C_mul, sub_mul, one_mul,
    coeff_sub, coeff_X_mul, coeff_derivative, hnext, zero_mul, zero_sub]
  by_cases he : k = l+1
  · subst k
    simp only [Nat.cast_add, Nat.cast_one]
    field_simp
    ring
  · have hz : p.coeff (l+1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    simp [hz]

def rootInversePolynomial (q k : ℕ) : ℚ[X] :=
  degreeReducingPolynomial k (rootBernsteinPolynomial q k)

theorem natDegree_rootInversePolynomial (q k : ℕ) (hk : 0 < k) :
    (rootInversePolynomial q k).natDegree ≤ k-1 :=
  natDegree_degreeReducingPolynomial hk _ (natDegree_rootBernsteinPolynomial_le q k)

def rootInverseValue (q k : ℕ) (s : ℝ) : ℝ := aeval s (rootInversePolynomial q k)

theorem rootInverseValue_eq (q k : ℕ) (s : ℝ) :
    rootInverseValue q k s = bernstein q k s + (1-s) / k * deriv (bernstein q k) s := by
  simp only [rootInverseValue, rootInversePolynomial, degreeReducingPolynomial,
    map_add, map_mul, aeval_C, map_div₀, map_one, map_natCast, map_sub, aeval_X,
    aeval_rootBernsteinPolynomial, deriv_bernstein]
  ring

theorem continuous_rootInverseValue (q k : ℕ) : Continuous (rootInverseValue q k) :=
  (rootInversePolynomial q k).differentiable_aeval.continuous

theorem rootInverseValue_zero (q k : ℕ) (hq : 0 < q) :
    rootInverseValue q k 0 = 1 := by
  rw [rootInverseValue_eq, deriv_bernstein_zero q k hq]
  simp [bernstein_zero]

theorem hasDerivAt_rootInverseValue (q k : ℕ) (hk : 0 < k) (s : ℝ) :
    HasDerivAt (rootInverseValue q k)
      ((((k : ℝ)-1) * deriv (bernstein q k) s +
        (1-s) * deriv (deriv (bernstein q k)) s) / k) s := by
  have hd : HasDerivAt (deriv (bernstein q k))
      (deriv (deriv (bernstein q k)) s) s := by
    have he := funext (deriv_bernstein q k)
    rw [he]
    exact (rootBernsteinPolynomial q k).derivative.differentiable_aeval s |>.hasDerivAt
  have h := (hasDerivAt_bernstein q k s).add
    ((((hasDerivAt_id s).const_sub 1).div_const (k : ℝ)).mul hd)
  have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
  convert h using 1
  · exact funext (rootInverseValue_eq q k)
  · dsimp
    rw [deriv_bernstein]
    field_simp
    ring

theorem deriv_rootInverseValue (q k : ℕ) (hk : 0 < k) (s : ℝ) :
    deriv (rootInverseValue q k) s =
      (((k : ℝ)-1) * deriv (bernstein q k) s +
        (1-s) * deriv (deriv (bernstein q k)) s) / k :=
  (hasDerivAt_rootInverseValue q k hk s).deriv

theorem deriv_bernstein_nonpos (q n : ℕ) (hq : n+2 ≤ q)
    (hthreshold : n*(n+1) < q) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    deriv (bernstein q (n+2)) s ≤ 0 := by
  have ha := (strictConcaveOn_bernstein q n hq hthreshold).strictAntiOn_deriv
    (fun x _ => (hasDerivAt_bernstein q (n+2) x).differentiableAt)
  have h := ha.antitoneOn (show (0 : ℝ) ∈ Icc 0 1 by constructor <;> norm_num) hs hs.1
  rwa [deriv_bernstein_zero q (n+2) (by omega)] at h

theorem deriv_rootInverseValue_neg (q n : ℕ) (hq : n+2 ≤ q)
    (hthreshold : n*(n+1) < q) {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    deriv (rootInverseValue q (n+2)) s < 0 := by
  rw [deriv_rootInverseValue q (n+2) (by omega)]
  apply div_neg_of_neg_of_pos _ (by positivity)
  exact add_neg_of_nonpos_of_neg
    (mul_nonpos_of_nonneg_of_nonpos (by simp only [Nat.cast_add, Nat.cast_ofNat]; linarith [Nat.cast_nonneg (α := ℝ) n])
      (deriv_bernstein_nonpos q n hq hthreshold ⟨hs.1,hs.2.le⟩))
    (mul_neg_of_pos_of_neg (sub_pos.mpr hs.2)
      (deriv_deriv_bernstein_neg q n hq hthreshold hs))

/-- This strictly decreasing polynomial singles out the relevant inverse root. -/
theorem strictAntiOn_rootInverseValue (q n : ℕ) (hq : n+2 ≤ q)
    (hthreshold : n*(n+1) < q) :
    StrictAntiOn (rootInverseValue q (n+2)) (Ico (0 : ℝ) 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Ico _ _)
    (continuous_rootInverseValue q (n+2)).continuousOn
  intro s hs
  exact deriv_rootInverseValue_neg q n hq hthreshold (interior_subset hs)

end SingletonTransfer
