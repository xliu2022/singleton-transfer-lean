module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# A product lower bound when no coordinate is heavy

This is the logarithmic part of the manuscript's coordinate budget lemma.
The bound on every coordinate gives a positive margin below one for each
section mass. Logarithms are used only after this margin is established.
The exponent in the final power of two is a real exponent.
-/

@[expose] public section

namespace SingletonTransfer.CoordinateBudget

open scoped BigOperators

/-- The square-root budget gives a uniform positive margin below one. -/
theorem no_heavy_section_margin {b x s : ℝ} (hb : 1 ≤ b) (hx0 : 0 ≤ x)
    (hssqrt : s ≤ Real.sqrt x) (hx : x ≤ 1 - 1 / (2 * b)) :
    1 / (4 * b) ≤ 1 - s := by
  have hbpos : 0 < b := lt_of_lt_of_le (by norm_num) hb
  have hden : 0 < 4 * b := by positivity
  have hquarter : 1 / (4 * b) ≤ (1 / 4 : ℝ) :=
    (div_le_iff₀ hden).mpr (by nlinarith only [hb])
  have hright : 0 ≤ 1 - 1 / (4 * b) := by linarith only [hquarter]
  have hroot : Real.sqrt x ≤ 1 - 1 / (4 * b) := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg x) hright).mp
    rw [Real.sq_sqrt hx0]
    have heq : 1 / (2 * b) = 2 * (1 / (4 * b)) := by
      field_simp [ne_of_gt hbpos]
      ring
    rw [heq] at hx
    nlinarith only [hx, sq_nonneg (1 / (4 * b))]
  linarith only [hssqrt, hroot]

/-- The standard logarithmic bound, on its positive-denominator domain. -/
theorem neg_log_one_sub_le {s : ℝ} (hs : s < 1) :
    -Real.log (1 - s) ≤ s / (1 - s) := by
  have hd : 0 < 1 - s := by linarith only [hs]
  have hlog := Real.one_sub_inv_le_log_of_pos hd
  have heq : 1 - (1 - s)⁻¹ = -(s / (1 - s)) := by
    field_simp [ne_of_gt hd]
    ring
  rw [heq] at hlog
  linarith only [hlog]

/-- The logarithmic loss of one coordinate is charged to its linear budget. -/
theorem no_heavy_neg_log_le {b x s : ℝ} (hb : 1 ≤ b) (hx0 : 0 ≤ x)
    (hs0 : 0 ≤ s) (hslinear : s ≤ b * x) (hssqrt : s ≤ Real.sqrt x)
    (hx : x ≤ 1 - 1 / (2 * b)) :
    -Real.log (1 - s) ≤ 4 * b ^ 2 * x := by
  have hbpos : 0 < b := lt_of_lt_of_le (by norm_num) hb
  have hden : 0 < 4 * b := by positivity
  have hmargin := no_heavy_section_margin hb hx0 hssqrt hx
  have hd : 0 < 1 - s := lt_of_lt_of_le (by positivity) hmargin
  have hratio : s / (1 - s) ≤ (4 * b) * s := by
    apply (div_le_iff₀ hd).mpr
    have hunit : 1 ≤ (1 - s) * (4 * b) := (div_le_iff₀ hden).mp hmargin
    have hmul := mul_le_mul_of_nonneg_left hunit hs0
    nlinarith only [hmul]
  calc
    -Real.log (1 - s) ≤ s / (1 - s) :=
      neg_log_one_sub_le (by linarith only [hd])
    _ ≤ (4 * b) * s := hratio
    _ ≤ (4 * b) * (b * x) :=
      mul_le_mul_of_nonneg_left hslinear hden.le
    _ = 4 * b ^ 2 * x := by ring

/-- A weak numerical comparison suffices for the strict budget threshold. -/
theorem two_rpow_le_exp (b : ℝ) :
    (2 : ℝ) ^ (-8 * b ^ 2) ≤ Real.exp (-4 * b ^ 2) := by
  have hlog : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    exact h
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  apply Real.exp_le_exp.mpr
  nlinarith only [mul_le_mul_of_nonneg_right hlog (sq_nonneg b)]

/-- Sum the logarithmic coordinate losses and exponentiate. -/
theorem exp_lower_bound_of_no_heavy_coordinate {ι : Type*} [Fintype ι]
    {b : ℝ} {x s : ι → ℝ} (hb : 1 ≤ b) (hx0 : ∀ i, 0 ≤ x i)
    (hsum : ∑ i, x i ≤ 1) (hs0 : ∀ i, 0 ≤ s i)
    (hslinear : ∀ i, s i ≤ b * x i) (hssqrt : ∀ i, s i ≤ Real.sqrt (x i))
    (hall : ∀ i, x i ≤ 1 - 1 / (2 * b)) :
    Real.exp (-4 * b ^ 2) ≤ ∏ i, (1 - s i) := by
  classical
  have hbpos : 0 < b := lt_of_lt_of_le (by norm_num) hb
  have hpositive : ∀ i, 0 < 1 - s i := by
    intro i
    exact lt_of_lt_of_le (by positivity)
      (no_heavy_section_margin hb (hx0 i) (hssqrt i) (hall i))
  have hlogsum : (∑ i, -Real.log (1 - s i)) ≤ 4 * b ^ 2 := by
    calc
      (∑ i, -Real.log (1 - s i)) ≤ ∑ i, 4 * b ^ 2 * x i :=
        Finset.sum_le_sum fun i _ =>
          no_heavy_neg_log_le hb (hx0 i) (hs0 i) (hslinear i) (hssqrt i) (hall i)
      _ = (4 * b ^ 2) * ∑ i, x i := by rw [Finset.mul_sum]
      _ ≤ (4 * b ^ 2) * 1 :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 4 * b ^ 2 := mul_one _
  have hprodpos : 0 < ∏ i, (1 - s i) := Finset.prod_pos fun i _ => hpositive i
  have hlogs : Real.log (∏ i, (1 - s i)) = ∑ i, Real.log (1 - s i) :=
    Real.log_prod fun i _ => (hpositive i).ne'
  have hlower : -4 * b ^ 2 ≤ Real.log (∏ i, (1 - s i)) := by
    rw [hlogs]
    rw [Finset.sum_neg_distrib] at hlogsum
    linarith only [hlogsum]
  calc
    Real.exp (-4 * b ^ 2) ≤ Real.exp (Real.log (∏ i, (1 - s i))) :=
      Real.exp_le_exp.mpr hlower
    _ = ∏ i, (1 - s i) := Real.exp_log hprodpos

/-- A small product forces a coordinate above the manuscript's heavy cutoff. -/
theorem product_lower_bound_of_no_heavy_coordinate {ι : Type*} [Fintype ι]
    {b : ℝ} {x s : ι → ℝ} (hb : 1 ≤ b) (hx0 : ∀ i, 0 ≤ x i)
    (hsum : ∑ i, x i ≤ 1) (hs0 : ∀ i, 0 ≤ s i)
    (hslinear : ∀ i, s i ≤ b * x i) (hssqrt : ∀ i, s i ≤ Real.sqrt (x i))
    (hall : ∀ i, x i ≤ 1 - 1 / (2 * b)) :
    (2 : ℝ) ^ (-8 * b ^ 2) ≤ ∏ i, (1 - s i) :=
  (two_rpow_le_exp b).trans
    (exp_lower_bound_of_no_heavy_coordinate hb hx0 hsum hs0 hslinear hssqrt hall)

end SingletonTransfer.CoordinateBudget
