module

public import SingletonTransfer.Regularity.Relative

/-!
# Actual retained-vertex budgets for graph colour approximation

An exact retained/discarded count identity converts a discarded fraction
into a bound on the old-to-retained vertex ratio. Choosing the old host
edit tolerance with the square of this retained fraction pays for the
change of normalization. The remaining collision term is left explicit.
-/

@[expose] public section

namespace SingletonTransfer.Regularity

/-- An exact count identity and a discarded fraction give the actual
retained-volume lower bound. -/
theorem retained_count_lower_bound {N R E : ℕ} (hsum : R + E = N)
    {ρ : ℝ} (hdiscard : (E : ℝ) ≤ ρ * N) :
    (1 - ρ) * (N : ℝ) ≤ R := by
  have hsum' : (R : ℝ) + E = N := by exact_mod_cast hsum
  nlinarith only [hsum', hdiscard]

/-- A positive old vertex set retains an actual vertex whenever the
discarded fraction is strictly less than one. -/
theorem retained_count_pos {N R E : ℕ} (hN : 0 < N) (hsum : R + E = N)
    {ρ : ℝ} (hρ : ρ < 1) (hdiscard : (E : ℝ) ≤ ρ * N) : 0 < R := by
  have hpos : (0 : ℝ) < R :=
    (mul_pos (sub_pos.mpr hρ) (Nat.cast_pos.mpr hN)).trans_le
      (retained_count_lower_bound hsum hdiscard)
  exact Nat.cast_pos.mp hpos

/-- The normalization ratio depends only on the discarded fraction, not
the number of child classes. -/
theorem retained_old_ratio_le {N R E : ℕ} (hN : 0 < N) (hsum : R + E = N)
    {ρ : ℝ} (hρ : ρ < 1) (hdiscard : (E : ℝ) ≤ ρ * N) :
    (N : ℝ) / R ≤ (1 - ρ)⁻¹ := by
  have hR : (0 : ℝ) < R := Nat.cast_pos.mpr (retained_count_pos hN hsum hρ hdiscard)
  rw [inv_eq_one_div]
  apply (div_le_div_iff₀ hR (sub_pos.mpr hρ)).mpr
  nlinarith only [retained_count_lower_bound hsum hdiscard]

/-- The square normalization loss is paid before the later approximation
budget is chosen. The additive collision charge may be any real number. -/
theorem pair_error_budget_of_ratio {ν ρ x β z : ℝ}
    (hν : 0 ≤ ν) (hρ : ρ < 1) (hx : 0 ≤ x)
    (hratio : x ≤ (1 - ρ)⁻¹) (hβ : β ≤ ν / 2) :
    (ν * (1 - ρ) ^ 2 / 2) * x ^ 2 + z + β ≤ ν + z := by
  have hκ : 0 < 1 - ρ := sub_pos.mpr hρ
  have hscaled : (1 - ρ) * x ≤ 1 := by
    have hm := mul_le_mul_of_nonneg_left hratio hκ.le
    simpa only [mul_inv_cancel₀ hκ.ne'] using hm
  have hsquare := mul_self_le_mul_self (mul_nonneg hκ.le hx) hscaled
  have hmul := mul_le_mul_of_nonneg_left hsquare
    (div_nonneg hν (by norm_num : (0 : ℝ) ≤ 2))
  nlinarith only [hmul, hβ]

/-- The actual old and retained vertex counts turn the two edit budgets
into the requested final budget, retaining the explicit collision term. -/
theorem retained_pair_edit_budget {N R E : ℕ} (hN : 0 < N)
    (hsum : R + E = N) {ρ ν β z : ℝ} (hρ : ρ < 1)
    (hdiscard : (E : ℝ) ≤ ρ * N) (hν : 0 ≤ ν) (hβ : β ≤ ν / 2) :
    (ν * (1 - ρ) ^ 2 / 2) * ((N : ℝ) / R) ^ 2 + z / R + β ≤ ν + z / R :=
  pair_error_budget_of_ratio hν hρ (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (retained_old_ratio_le hN hsum hρ hdiscard) hβ

end SingletonTransfer.Regularity
