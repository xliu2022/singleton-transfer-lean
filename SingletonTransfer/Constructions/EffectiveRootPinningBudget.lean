module

public import SingletonTransfer.Constructions.RootPinningSampleSize

/-!
# Executable root-pinning parameters

The pinning gap `1 / T` has an explicit integer sample size and a positive
rational pair tolerance. No real-valued search or choice occurs in either
definition. The estimates control the same actual sampling event used by
the bounded root-forcing construction.
-/

@[expose] public section

namespace SingletonTransfer.Palette

def rootPinningSampleSize (q T : ℕ) : ℕ :=
  1536 * (q + 1) * T ^ 4 + 6 * T + 4

def rootPinningPairTolerance (q T : ℕ) : ℚ :=
  1 / (24 * (((q + 1) * rootPinningSampleSize q T : ℕ) : ℚ) ^ 2)

theorem rootPinningSampleSize_bounds (q : ℕ) {T : ℕ} (hT : 1 ≤ T) :
    3 ≤ rootPinningSampleSize q T ∧
      3 / (rootPinningSampleSize q T : ℝ) ≤ (1 / (T : ℝ)) / 2 ∧
      3 * (q + 1 : ℕ) * (rootPinningSampleSize q T : ℝ) *
        Real.exp (-(rootPinningSampleSize q T : ℝ) * (1 / (T : ℝ)) ^ 2 / 8) < 1 / 4 := by
  have hT0 : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hm : 3 ≤ rootPinningSampleSize q T := by unfold rootPinningSampleSize; omega
  have hm0 : (0 : ℝ) < rootPinningSampleSize q T := Nat.cast_pos.mpr (by omega)
  have hq0 : (0 : ℝ) < (q + 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  have hmform : (rootPinningSampleSize q T : ℝ) =
      1536 * (q + 1 : ℕ) * (T : ℝ) ^ 4 + 6 * T + 4 := by
    simp only [rootPinningSampleSize, Nat.cast_add, Nat.cast_mul,
      Nat.cast_pow, Nat.cast_ofNat]
  have hlinear : 6 * (T : ℝ) ≤ rootPinningSampleSize q T := by
    rw [hmform]
    nlinarith only [mul_nonneg hq0.le (pow_nonneg hT0.le 4)]
  have hpower : 1536 * (q + 1 : ℕ) * (T : ℝ) ^ 4 <
      rootPinningSampleSize q T := by
    rw [hmform]
    linarith only [hT0]
  refine ⟨hm, ?_, ?_⟩
  · rw [show 1 / (T : ℝ) / 2 = 1 / (2 * T) by ring]
    apply (div_le_div_iff₀ hm0 (by positivity : (0 : ℝ) < 2 * T)).mpr
    nlinarith only [hlinear]
  · let a : ℝ := (1 / (T : ℝ)) ^ 2 / 8
    have ha : 0 < a := by dsimp only [a]; positivity
    have htail : 24 * (q + 1 : ℕ) / a ^ 2 < rootPinningSampleSize q T := by
      have he : 24 * (q + 1 : ℕ) / a ^ 2 =
          1536 * (q + 1 : ℕ) * (T : ℝ) ^ 4 := by
        dsimp only [a]
        field_simp
        ring
      rwa [he]
    have hmul := (div_lt_iff₀ (sq_pos_of_pos ha)).mp htail
    have hscaled := mul_lt_mul_of_pos_right hmul hm0
    have hexp := Real.quadratic_le_exp_of_nonneg (mul_nonneg ha.le hm0.le)
    have hbound : 12 * (q + 1 : ℕ) * (rootPinningSampleSize q T : ℝ) <
        Real.exp (a * rootPinningSampleSize q T) := by
      nlinarith only [hscaled, hexp, mul_pos ha hm0]
    have he : -(rootPinningSampleSize q T : ℝ) * (1 / (T : ℝ)) ^ 2 / 8 =
        -(a * rootPinningSampleSize q T) := by dsimp only [a]; ring
    rw [he, Real.exp_neg, ← div_eq_mul_inv]
    apply (div_lt_iff₀ (Real.exp_pos _)).mpr
    linarith only [hbound]

theorem rootPinningPairTolerance_pos (q T : ℕ) :
    0 < rootPinningPairTolerance q T := by
  have hm : 0 < rootPinningSampleSize q T := by unfold rootPinningSampleSize; omega
  unfold rootPinningPairTolerance
  positivity

theorem rootPinningPairTolerance_cast (q T : ℕ) :
    (rootPinningPairTolerance q T : ℝ) =
      1 / (24 * ((q + 1 : ℕ) * (rootPinningSampleSize q T : ℝ)) ^ 2) := by
  simp only [rootPinningPairTolerance, Rat.cast_div, Rat.cast_one, Rat.cast_mul,
    Rat.cast_pow, Rat.cast_ofNat, Rat.cast_natCast, Nat.cast_mul]

theorem rootPinningBudget (q : ℕ) {T : ℕ} (hT : 1 ≤ T) :
    3 ≤ rootPinningSampleSize q T ∧
      0 < (rootPinningPairTolerance q T : ℝ) ∧
      3 / (rootPinningSampleSize q T : ℝ) ≤ (1 / (T : ℝ)) / 2 ∧
      3 * (q + 1 : ℕ) * (rootPinningSampleSize q T : ℝ) *
          Real.exp (-(rootPinningSampleSize q T : ℝ) * (1 / (T : ℝ)) ^ 2 / 8) +
        3 * ((q + 1 : ℕ) * (rootPinningSampleSize q T : ℝ)) ^ 2 *
          (rootPinningPairTolerance q T : ℝ) < 1 := by
  obtain ⟨hm, hcollision, htail⟩ := rootPinningSampleSize_bounds q hT
  have hm0 : (0 : ℝ) < rootPinningSampleSize q T := Nat.cast_pos.mpr (by omega)
  have hq0 : (0 : ℝ) < (q + 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  refine ⟨hm, Rat.cast_pos.mpr (rootPinningPairTolerance_pos q T), hcollision, ?_⟩
  have he : 3 * ((q + 1 : ℕ) * (rootPinningSampleSize q T : ℝ)) ^ 2 *
      (rootPinningPairTolerance q T : ℝ) = 1 / 8 := by
    rw [rootPinningPairTolerance_cast]
    field_simp
    ring
  rw [he]
  linarith only [htail]

end SingletonTransfer.Palette
