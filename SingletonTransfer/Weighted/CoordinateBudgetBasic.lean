module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Elementary bounds for a coordinate budget

Once one coordinate carries more than `1 - 1/(2*b)` of the budget, the
remaining coordinates have total section mass below one half. A finite
product estimate then gives the manuscript's lower bound `(1 - x j)/4`.
-/

@[expose] public section

namespace SingletonTransfer.CoordinateBudget

open scoped BigOperators

variable {ι : Type*}

/-- The finite product bound, including the empty set. -/
theorem one_sub_sum_le_prod_one_sub (S : Finset ι) (s : ι → ℝ)
    (hs0 : ∀ i ∈ S, 0 ≤ s i) (hs1 : ∀ i ∈ S, s i ≤ 1) :
    1 - ∑ i ∈ S, s i ≤ ∏ i ∈ S, (1 - s i) := by
  classical
  revert hs0 hs1
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
      intro hs0 hs1
      have ha0 : 0 ≤ s a := hs0 a (Finset.mem_insert_self a S)
      have ha1 : s a ≤ 1 := hs1 a (Finset.mem_insert_self a S)
      have hS0 : ∀ i ∈ S, 0 ≤ s i :=
        fun i hi => hs0 i (Finset.mem_insert_of_mem hi)
      have hS1 : ∀ i ∈ S, s i ≤ 1 :=
        fun i hi => hs1 i (Finset.mem_insert_of_mem hi)
      have hsum0 : 0 ≤ ∑ i ∈ S, s i := Finset.sum_nonneg hS0
      have hproduct := mul_le_mul_of_nonneg_left (ih hS0 hS1)
        (sub_nonneg.mpr ha1)
      rw [Finset.sum_insert ha, Finset.prod_insert ha]
      calc
        1 - (s a + ∑ i ∈ S, s i) ≤
            (1 - s a) * (1 - ∑ i ∈ S, s i) := by
              nlinarith [mul_nonneg ha0 hsum0]
        _ ≤ (1 - s a) * ∏ i ∈ S, (1 - s i) := hproduct

variable [Fintype ι]

theorem coordinate_le_one {x : ι → ℝ} (hx0 : ∀ i, 0 ≤ x i)
    (hsum : ∑ i, x i ≤ 1) (j : ι) : x j ≤ 1 := by
  exact (Finset.single_le_sum (fun i _ => hx0 i) (Finset.mem_univ j)).trans hsum

theorem section_le_one {x s : ι → ℝ} (hx0 : ∀ i, 0 ≤ x i)
    (hsum : ∑ i, x i ≤ 1) (hssqrt : ∀ i, s i ≤ Real.sqrt (x i))
    (j : ι) : s j ≤ 1 :=
  (hssqrt j).trans (Real.sqrt_le_one.mpr (coordinate_le_one hx0 hsum j))

theorem one_sub_sqrt_ge_half {x : ℝ} (hx0 : 0 ≤ x) :
    (1 - x) / 2 ≤ 1 - Real.sqrt x := by
  nlinarith [sq_nonneg (1 - Real.sqrt x), Real.sq_sqrt hx0]

/-- The product has the required lower bound once a heavy coordinate is known. -/
theorem heavy_coordinate_product_lower [DecidableEq ι] {b : ℝ} {x s : ι → ℝ}
    (hb : 1 ≤ b) (hx0 : ∀ i, 0 ≤ x i) (hsum : ∑ i, x i ≤ 1)
    (hs0 : ∀ i, 0 ≤ s i) (hslinear : ∀ i, s i ≤ b * x i)
    (hssqrt : ∀ i, s i ≤ Real.sqrt (x i)) (j : ι)
    (hj : 1 - 1 / (2 * b) < x j) :
    (1 - x j) / 4 ≤ ∏ i, (1 - s i) := by
  have hbpos : 0 < b := lt_of_lt_of_le zero_lt_one hb
  have hs1 : ∀ i, s i ≤ 1 := section_le_one hx0 hsum hssqrt
  have hxrest : (∑ i ∈ Finset.univ.erase j, x i) ≤ 1 - x j := by
    have hsplit := Finset.sum_erase_add Finset.univ x (Finset.mem_univ j)
    linarith
  have hsrest : (∑ i ∈ Finset.univ.erase j, s i) ≤ b * (1 - x j) := by
    calc
      (∑ i ∈ Finset.univ.erase j, s i) ≤
          ∑ i ∈ Finset.univ.erase j, b * x i :=
            Finset.sum_le_sum fun i _ => hslinear i
      _ = b * ∑ i ∈ Finset.univ.erase j, x i := by rw [Finset.mul_sum]
      _ ≤ b * (1 - x j) := mul_le_mul_of_nonneg_left hxrest hbpos.le
  have hsmall : b * (1 - x j) < 1 / 2 := by
    have hgap : 1 - x j < 1 / (2 * b) := by linarith
    have hmul : (1 - x j) * (2 * b) < 1 :=
      (lt_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hbpos)).mp hgap
    nlinarith
  have hrestprod : (1 / 2 : ℝ) ≤ ∏ i ∈ Finset.univ.erase j, (1 - s i) := by
    have hprod := one_sub_sum_le_prod_one_sub (Finset.univ.erase j) s
      (fun i _ => hs0 i) (fun i _ => hs1 i)
    linarith
  have hsingle : (1 - x j) / 2 ≤ 1 - s j := by
    have hroot := one_sub_sqrt_ge_half (hx0 j)
    linarith [hssqrt j]
  calc
    (1 - x j) / 4 = ((1 - x j) / 2) * (1 / 2) := by ring
    _ ≤ (1 - s j) * (1 / 2) :=
      mul_le_mul_of_nonneg_right hsingle (by norm_num)
    _ ≤ (1 - s j) * ∏ i ∈ Finset.univ.erase j, (1 - s i) :=
      mul_le_mul_of_nonneg_left hrestprod (sub_nonneg.mpr (hs1 j))
    _ = ∏ i, (1 - s i) :=
      Finset.mul_prod_erase Finset.univ (fun i => 1 - s i) (Finset.mem_univ j)

end SingletonTransfer.CoordinateBudget
