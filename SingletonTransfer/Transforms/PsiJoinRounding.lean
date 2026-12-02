module

public import SingletonTransfer.Transforms.Psi
public import Mathlib.Algebra.Order.Floor.Semiring

/-! # The exact rounding budget for the rational join -/

@[expose] public section

namespace SingletonTransfer

theorem psi_join_deficit_bounds (q n t : ℕ) {a : ℝ} (ha : a ≤ 1)
    (ht_upper : (t : ℝ) ≤ (1 - a) * n)
    (ht_lower : (1 - a) * n - 1 ≤ (t : ℝ)) :
    (1 - a) * n - 1 ≤ (1 - psi q a) * ((n : ℝ) + (q : ℝ) * t) ∧
      (t : ℝ) ≤ (1 - psi q a) * ((n : ℝ) + (q : ℝ) * t) := by
  have hden := psi_denominator_pos q ha
  have hx := sub_nonneg.mpr ha
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  rw [one_sub_psi, div_mul_eq_mul_div]
  constructor
  · apply (le_div_iff₀ hden).mpr
    have hround := mul_le_mul_of_nonneg_left
      (show (1 - a) * n - t ≤ 1 by linarith) (mul_nonneg hq hx)
    nlinarith
  · apply (le_div_iff₀ hden).mpr
    nlinarith

theorem psi_join_floor_deficit_bounds (q n : ℕ) {a : ℝ} (ha : a ≤ 1) :
    let t := ⌊(1 - a) * n⌋₊
    (1 - a) * n - 1 ≤ (1 - psi q a) * ((n : ℝ) + (q : ℝ) * t) ∧
      (t : ℝ) ≤ (1 - psi q a) * ((n : ℝ) + (q : ℝ) * t) := by
  apply psi_join_deficit_bounds q n _ ha
  · exact Nat.floor_le (mul_nonneg (sub_nonneg.mpr ha) (Nat.cast_nonneg _))
  · exact (Nat.sub_one_lt_floor _).le

end SingletonTransfer
