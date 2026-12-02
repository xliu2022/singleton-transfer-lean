module

public import SingletonTransfer.Weighted.CoordinateBudgetBasic
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! # A small complementary product concentrates a finite coordinate budget -/

@[expose] public section

namespace SingletonTransfer.CoordinateBudget

open scoped BigOperators

theorem log_one_sub_chord {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    -2 * Real.log 2 * x ≤ Real.log (1 - x) := by
  have h : (1 - 2 * x) • Real.log 1 + (2 * x) • Real.log (1 / 2) ≤
      Real.log ((1 - 2 * x) • (1 : ℝ) + (2 * x) • (1 / 2 : ℝ)) :=
    strictConcaveOn_log_Ioi.concaveOn.2
      (by norm_num) (by norm_num) (by linarith) (by positivity) (by ring)
  have he : (1 - 2 * x) * 1 + (2 * x) * (1 / 2) = 1 - x := by ring
  have hl : Real.log (1 / 2) = -Real.log 2 := by rw [one_div, Real.log_inv]
  simp only [smul_eq_mul, Real.log_one, mul_zero, zero_add, he, hl] at h
  linarith only [h]

theorem quarter_lt_product_of_half_bound {I : Type*} [Fintype I]
    (b : I → ℝ) (hb0 : ∀ i, 0 ≤ b i) (hbhalf : ∀ i, b i ≤ 1 / 2)
    (hsum : ∑ i, b i < 1) : 1 / 4 < ∏ i, (1 - b i) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpositive (i : I) : 0 < 1 - b i := by linarith only [hbhalf i]
  have hprodpos := Finset.prod_pos (fun i (_ : i ∈ Finset.univ) => hpositive i)
  have hlogs : Real.log (∏ i, (1 - b i)) = ∑ i, Real.log (1 - b i) :=
    Real.log_prod (fun i _ => (hpositive i).ne')
  have hsumlog := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => log_one_sub_chord (hb0 i) (hbhalf i))
  rw [← Finset.mul_sum] at hsumlog
  have hquarter : Real.log (1 / 4) = -2 * Real.log 2 := by
    rw [show (1 / 4 : ℝ) = ((2 : ℝ) ^ 2)⁻¹ by norm_num, Real.log_inv, Real.log_pow]
    norm_num
  apply (Real.log_lt_log_iff (by norm_num : (0 : ℝ) < 1 / 4) hprodpos).mp
  rw [hquarter, hlogs]
  nlinarith only [hsumlog, mul_lt_mul_of_pos_left hsum hlog2]

theorem exists_coordinate_of_small_product {I : Type*} [Fintype I] [DecidableEq I]
    (b : I → ℝ) (hb0 : ∀ i, 0 ≤ b i) (hsum : ∑ i, b i < 1) {κ : ℝ}
    (hprod : ∏ i, (1 - b i) ≤ κ) (hκ : κ < 1 / 4) :
    ∃ j, 1 / 2 < b j ∧ 1 - b j < 2 * κ := by
  have hb1 (i : I) : b i < 1 :=
    (Finset.single_le_sum (fun j _ => hb0 j) (Finset.mem_univ i)).trans_lt hsum
  have hex : ∃ j, 1 / 2 < b j := by
    by_contra h
    have hall (j : I) : b j ≤ 1 / 2 := le_of_not_gt (fun hj => h ⟨j, hj⟩)
    exact (not_lt_of_ge hprod) (hκ.trans (quarter_lt_product_of_half_bound b hb0 hall hsum))
  obtain ⟨j, hj⟩ := hex
  have hrest : b j < ∏ i ∈ Finset.univ.erase j, (1 - b i) := by
    have hsplit := Finset.sum_erase_add Finset.univ b (Finset.mem_univ j)
    have hlow := one_sub_sum_le_prod_one_sub (Finset.univ.erase j) b
      (fun i _ => hb0 i) (fun i _ => (hb1 i).le)
    linarith only [hsplit, hsum, hlow]
  have hmul := mul_lt_mul_of_pos_left hrest (sub_pos.mpr (hb1 j))
  rw [Finset.mul_prod_erase Finset.univ (fun i => 1 - b i) (Finset.mem_univ j)] at hmul
  have hhalf := mul_lt_mul_of_pos_left hj (sub_pos.mpr (hb1 j))
  refine ⟨j, hj, ?_⟩
  linarith only [hhalf, hmul, hprod]

end SingletonTransfer.CoordinateBudget
