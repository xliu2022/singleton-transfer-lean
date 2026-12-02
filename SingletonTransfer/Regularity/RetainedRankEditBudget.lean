module

public import SingletonTransfer.Regularity.RetainedPairEditBudget

/-!
# Retained-domain edit budgets at every rank

The old-to-retained normalization factor is raised to the actual edge rank.
Choosing the old source tolerance with (1-rho)^k pays it before any later
regularity, balance or test schedule is supplied.
-/

@[expose] public section

namespace SingletonTransfer.Regularity

/-- The rank-dependent budget absorbs the normalization ratio uniformly. -/
theorem rank_error_budget_of_ratio (k : ℕ) {ν ρ x β z : ℝ}
    (hν : 0 ≤ ν) (hρ : ρ < 1) (hx : 0 ≤ x)
    (hratio : x ≤ (1 - ρ)⁻¹) (hβ : β ≤ ν / 2) :
    (ν * (1 - ρ) ^ k / 2) * x ^ k + z + β ≤ ν + z := by
  have hκ : 0 < 1 - ρ := sub_pos.mpr hρ
  have hscaled : (1 - ρ) * x ≤ 1 := by
    have hm := mul_le_mul_of_nonneg_left hratio hκ.le
    simpa only [mul_inv_cancel₀ hκ.ne'] using hm
  have hp : ((1 - ρ) * x) ^ k ≤ 1 :=
    pow_le_one₀ (mul_nonneg hκ.le hx) hscaled
  have hm := mul_le_mul_of_nonneg_left hp
    (div_nonneg hν (by norm_num : (0 : ℝ) ≤ 2))
  rw [mul_pow] at hm
  nlinarith only [hm, hβ]

/-- Actual retained and discarded counts supply the general-rank ratio. -/
theorem retained_rank_edit_budget (k : ℕ) {N R E : ℕ} (hN : 0 < N)
    (hsum : R + E = N) {ρ ν β z : ℝ} (hρ : ρ < 1)
    (hdiscard : (E : ℝ) ≤ ρ * N) (hν : 0 ≤ ν) (hβ : β ≤ ν / 2) :
    (ν * (1 - ρ) ^ k / 2) * ((N : ℝ) / R) ^ k + z + β ≤ ν + z :=
  rank_error_budget_of_ratio k hν hρ
    (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (retained_old_ratio_le hN hsum hρ hdiscard) hβ

/-- Returning a pair edit count to the original host denominator improves
the residual collision charge from n/R to n/N. -/
theorem original_pair_edit_budget {N R E n : ℕ} {ν : ℝ}
    (hR : 0 < R) (hRN : R ≤ N) (hν : 0 ≤ ν)
    (herror : 2 * (E : ℝ) / (R : ℝ) ^ 2 ≤ ν + (n : ℝ) / R) :
    2 * (E : ℝ) / (N : ℝ) ^ 2 ≤ ν + (n : ℝ) / N := by
  have hRp : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr (hR.trans_le hRN)
  have hRN' : (R : ℝ) ≤ N := Nat.cast_le.mpr hRN
  have hc := (div_le_iff₀ (sq_pos_of_pos hRp)).mp herror
  have hc' : 2 * (E : ℝ) ≤ ν * (R : ℝ) ^ 2 + (n : ℝ) * R := by
    convert hc using 1
    field_simp
  have hsq := mul_le_mul_of_nonneg_left
    (mul_self_le_mul_self hRp.le hRN') hν
  have hn := mul_le_mul_of_nonneg_left hRN' (Nat.cast_nonneg n)
  apply (div_le_iff₀ (sq_pos_of_pos hNp)).mpr
  have heq : (ν + (n : ℝ) / N) * (N : ℝ) ^ 2 =
      ν * (N : ℝ) ^ 2 + (n : ℝ) * N := by field_simp
  rw [heq]
  nlinarith only [hc', hsq, hn]

end SingletonTransfer.Regularity
