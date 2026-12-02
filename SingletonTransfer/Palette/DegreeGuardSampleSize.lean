module

public import SingletonTransfer.Palette.GuardEmpiricalDegree

/-!
# An executable sample-size bound for degree guards

A polynomial bound is sufficient here. It avoids a logarithm or a
noncomputable choice of sample size, while controlling all prescribed
colors and all sample positions simultaneously.
-/

@[expose] public section

namespace SingletonTransfer.Palette

def degreeGuardSampleSize (N T : ℕ) : ℕ := N + 1024 * T ^ 4 + 6 * T + 3

theorem degreeGuardSampleSize_bounds (N : ℕ) {T : ℕ} (hT : 1 ≤ T) :
    2 ≤ degreeGuardSampleSize N T ∧ N ≤ degreeGuardSampleSize N T ∧
      3 / (degreeGuardSampleSize N T : ℝ) ≤ (1 / (T : ℝ)) / 2 ∧
      3 * ((N : ℝ) + degreeGuardSampleSize N T) *
        Real.exp (-(degreeGuardSampleSize N T : ℝ) * (1 / (T : ℝ)) ^ 2 / 8) < 1 := by
  have hT0 : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hmNat : 2 ≤ degreeGuardSampleSize N T := by unfold degreeGuardSampleSize; omega
  have hm0 : (0 : ℝ) < degreeGuardSampleSize N T := Nat.cast_pos.mpr (by omega)
  have hN : N ≤ degreeGuardSampleSize N T := by unfold degreeGuardSampleSize; omega
  have hmform : (degreeGuardSampleSize N T : ℝ) = (N : ℝ) + 1024 * (T : ℝ) ^ 4 + 6 * T + 3 := by
    simp only [degreeGuardSampleSize, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hlinear : 6 * (T : ℝ) ≤ degreeGuardSampleSize N T := by
    rw [hmform]
    nlinarith only [(Nat.cast_nonneg N : (0 : ℝ) ≤ N), pow_nonneg hT0.le 4]
  have hpower : 768 * (T : ℝ) ^ 4 < degreeGuardSampleSize N T := by
    rw [hmform]
    have hnon : 0 ≤ (N : ℝ) := Nat.cast_nonneg _
    nlinarith only [hnon, pow_pos hT0 4, hT0]
  refine ⟨hmNat, hN, ?_, ?_⟩
  · rw [show 1 / (T : ℝ) / 2 = 1 / (2 * T) by ring]
    apply (div_le_div_iff₀ hm0 (by positivity : (0 : ℝ) < 2 * T)).mpr
    nlinarith only [hlinear]
  · let a : ℝ := (1 / (T : ℝ)) ^ 2 / 8
    have ha : 0 < a := by dsimp only [a]; positivity
    have htail : 12 / a ^ 2 < degreeGuardSampleSize N T := by
      have he : 12 / a ^ 2 = 768 * (T : ℝ) ^ 4 := by
        dsimp only [a]
        field_simp
        ring
      rwa [he]
    have hmul := (div_lt_iff₀ (sq_pos_of_pos ha)).mp htail
    have hscaled := mul_lt_mul_of_pos_right hmul hm0
    have hexp := Real.quadratic_le_exp_of_nonneg (mul_nonneg ha.le hm0.le)
    have hbound : 6 * (degreeGuardSampleSize N T : ℝ) <
        Real.exp (a * degreeGuardSampleSize N T) := by
      nlinarith only [hscaled, hexp, mul_pos ha hm0]
    have hNR : (N : ℝ) ≤ degreeGuardSampleSize N T := Nat.cast_le.mpr hN
    have hnum : 3 * ((N : ℝ) + degreeGuardSampleSize N T) <
        Real.exp (a * degreeGuardSampleSize N T) := by linarith only [hNR, hbound]
    have he : -(degreeGuardSampleSize N T : ℝ) * (1 / (T : ℝ)) ^ 2 / 8 =
        -(a * degreeGuardSampleSize N T) := by dsimp only [a]; ring
    rw [he, Real.exp_neg, ← div_eq_mul_inv]
    exact (div_lt_one (Real.exp_pos _)).mpr hnum

end SingletonTransfer.Palette
