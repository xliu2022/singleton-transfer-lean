module

public import SingletonTransfer.Palette.BoundedRainbowCoordinateDegree

/-!
# A sample size chosen before all root-pinning palettes

A quadratic lower bound on the exponential supplies an elementary finite
sample bound. The root-pinning event budget depends only on the requested
gap and the number of roots.
-/

@[expose] public section

namespace SingletonTransfer.Palette

theorem exists_root_pinning_sample_size (q : ℕ) {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ m : ℕ, 3 ≤ m ∧ 3 / (m : ℝ) ≤ ξ / 2 ∧
      3 * (q + 1 : ℕ) * (m : ℝ) * Real.exp (-(m : ℝ) * ξ ^ 2 / 8) < 1 / 4 := by
  let a : ℝ := ξ ^ 2 / 8
  have ha : 0 < a := by dsimp only [a]; positivity
  obtain ⟨m, hm⟩ := exists_nat_gt (max (3 : ℝ)
    (max (6 / ξ) (24 * (q + 1 : ℕ) / a ^ 2)))
  have hsize : 3 < m := by
    exact_mod_cast lt_of_le_of_lt (le_max_left _ _) hm
  have hcollision := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hm
  have htail := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hm
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  refine ⟨m, hsize.le, ?_, ?_⟩
  · have hmul := (div_lt_iff₀ hξ).mp hcollision
    apply (div_le_iff₀ hmR).mpr
    nlinarith only [hmul]
  · have hmul := (div_lt_iff₀ (sq_pos_of_pos ha)).mp htail
    have hscaled := mul_lt_mul_of_pos_right hmul hmR
    have hexp := Real.quadratic_le_exp_of_nonneg (mul_nonneg ha.le hmR.le)
    have hbound : 12 * (q + 1 : ℕ) * (m : ℝ) < Real.exp (a * m) := by
      nlinarith only [hscaled, hexp, mul_pos ha hmR]
    have he : -(m : ℝ) * ξ ^ 2 / 8 = -(a * m) := by dsimp only [a]; ring
    rw [he, Real.exp_neg, ← div_eq_mul_inv]
    apply (div_lt_iff₀ (Real.exp_pos _)).mpr
    linarith only [hbound]

/-- One budget simultaneously controls all sample-coordinate failures
and every ordered pair of data positions. -/
theorem exists_root_pinning_budget (q : ℕ) {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ m : ℕ, 3 ≤ m ∧ ∃ ζ : ℝ, 0 < ζ ∧ 3 / (m : ℝ) ≤ ξ / 2 ∧
      3 * (q + 1 : ℕ) * (m : ℝ) * Real.exp (-(m : ℝ) * ξ ^ 2 / 8) +
        3 * ((q + 1 : ℕ) * (m : ℝ)) ^ 2 * ζ < 1 := by
  obtain ⟨m, hm, hcollision, htail⟩ := exists_root_pinning_sample_size q hξ
  let ζ : ℝ := 1 / (24 * ((q + 1 : ℕ) * (m : ℝ)) ^ 2)
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hqR : (0 : ℝ) < (q + 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  have hζ : 0 < ζ := by dsimp only [ζ]; positivity
  refine ⟨m, hm, ζ, hζ, hcollision, ?_⟩
  have he : 3 * ((q + 1 : ℕ) * (m : ℝ)) ^ 2 * ζ = 1 / 8 := by
    dsimp only [ζ]
    field_simp
    ring
  rw [he]
  linarith only [htail]

end SingletonTransfer.Palette
