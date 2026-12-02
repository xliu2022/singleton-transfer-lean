module

public import SingletonTransfer.Density.FaceSamplingBounds

/-!
# Uniform size bounds for splitting actual cells

The number of face tests grows exponentially in `n^(k-1)`, whereas the
colour-count tail decays exponentially in `n^k`. A linear cutoff in the
class order also absorbs the rounding cost of equitable rebalancing.
-/

@[expose] public section

namespace SingletonTransfer.Regularity.SplitSizeBounds

/-- A linear logarithmic condition controls all colours, both tails and
the extra ambient-size test. -/
theorem union_bound_lt_one {k n q C : ℕ} {b : ℝ}
    (hk : 1 ≤ k) (hn : 0 < n) (hq : 0 < q)
    (hlarge : Real.log (4 * (q : ℝ)) + C * Real.log 2 < b * n) :
    2 * (q : ℝ) * ((2 : ℝ) ^ (C * n ^ (k - 1)) + 1) *
      Real.exp (-b * (n : ℝ) ^ k) < 1 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hp : (1 : ℝ) ≤ (n : ℝ) ^ (k - 1) := one_le_pow₀ hn1
  have hppos : (0 : ℝ) < (n : ℝ) ^ (k - 1) := lt_of_lt_of_le zero_lt_one hp
  have hlog : 0 ≤ Real.log (4 * (q : ℝ)) := Real.log_nonneg (by linarith)
  have hlogscale := mul_le_mul_of_nonneg_left hp hlog
  have hkpow : k = (k - 1) + 1 := by omega
  have hnpow : (n : ℝ) ^ k = (n : ℝ) ^ (k - 1) * n := by
    conv_lhs => rw [hkpow]
    rw [pow_succ]
  have hnegative : Real.log (4 * (q : ℝ)) +
      C * (n : ℝ) ^ (k - 1) * Real.log 2 - b * (n : ℝ) ^ k < 0 := by
    have hprod := mul_pos (sub_pos.mpr hlarge) hppos
    rw [hnpow]
    nlinarith
  have hexp : (2 : ℝ) ^ (C * n ^ (k - 1)) =
      Real.exp ((C : ℝ) * (n : ℝ) ^ (k - 1) * Real.log 2) := by
    calc
      _ = (Real.exp (Real.log 2)) ^ (C * n ^ (k - 1)) := by
        rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      _ = Real.exp ((C * n ^ (k - 1) : ℕ) * Real.log 2) :=
        (Real.exp_nat_mul _ _).symm
      _ = _ := by simp only [Nat.cast_mul, Nat.cast_pow]
  have hmain : (4 * (q : ℝ)) * (2 : ℝ) ^ (C * n ^ (k - 1)) *
      Real.exp (-b * (n : ℝ) ^ k) < 1 := by
    rw [hexp, ← Real.exp_log (by positivity : (0 : ℝ) < 4 * (q : ℝ)),
      ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_lt_one_iff.mpr
    simpa only [sub_eq_add_neg, neg_mul] using hnegative
  refine lt_of_le_of_lt ?_ hmain
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  have hpow : (1 : ℝ) ≤ 2 ^ (C * n ^ (k - 1)) := one_le_pow₀ (by norm_num)
  have hfactor := mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ 2 * (q : ℝ))
  nlinarith

/-- One cutoff controls the failure probability and the additive rounding
cost at every larger class order. It depends only on fixed parameters. -/
theorem eventually_small_failure {k q C : ℕ} {a b : ℝ}
    (hk : 1 ≤ k) (hq : 0 < q) (ha : 0 < a) (hb : 0 < b) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      0 < n ∧ (q : ℝ) ≤ a * (n : ℝ) ^ k ∧
      2 * (q : ℝ) * ((2 : ℝ) ^ (C * n ^ (k - 1)) + 1) *
        Real.exp (-b * (n : ℝ) ^ k) < 1 := by
  obtain ⟨N, hN⟩ := exists_nat_gt
    (max 1 (max ((q : ℝ) / a)
      ((Real.log (4 * (q : ℝ)) + C * Real.log 2) / b)))
  refine ⟨N, ?_⟩
  intro n hn
  have hNn : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) < n := (lt_of_le_of_lt (le_max_left _ _) hN).trans_le hNn
  have hnNat : 0 < n := Nat.cast_pos.mp
    (show (0 : ℝ) < n from lt_trans zero_lt_one hn1)
  have hround : (q : ℝ) / a < n :=
    (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hN).trans_le hNn
  have hlinear : (Real.log (4 * (q : ℝ)) + C * Real.log 2) / b < n :=
    (lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hN).trans_le hNn
  refine ⟨hnNat, ?_, union_bound_lt_one hk hnNat hq ?_⟩
  · have hpow : (n : ℝ) ≤ (n : ℝ) ^ k := le_self_pow₀ hn1.le (by omega)
    have h := (div_lt_iff₀ ha).mp hround
    have hqn : (q : ℝ) ≤ a * n := by simpa only [mul_comm] using h.le
    exact hqn.trans (mul_le_mul_of_nonneg_left hpow ha.le)
  · have h := (div_lt_iff₀ hb).mp hlinear
    simpa only [mul_comm] using h

/-- The source size is at most the ambient size, so a count tolerance
proportional to the ambient size yields a tail of the required degree. -/
theorem tail_le_ambient_tail {m M n k : ℕ} {θ ρ : ℝ}
    (hm : 0 < m) (hmM : m ≤ M)
    (hlarge : ρ * (n : ℝ) ^ k ≤ M) :
    Real.exp (-2 * (θ * M) ^ 2 / m) ≤
      Real.exp (-(2 * θ ^ 2 * ρ) * (n : ℝ) ^ k) := by
  apply Real.exp_le_exp.mpr
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hmM' : (m : ℝ) ≤ M := by exact_mod_cast hmM
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have hscale : 2 * θ ^ 2 * ρ * (n : ℝ) ^ k ≤ 2 * θ ^ 2 * M := by
    have h := mul_le_mul_of_nonneg_left hlarge (by positivity : 0 ≤ 2 * θ ^ 2)
    simpa only [mul_assoc] using h
  have hMm : (M : ℝ) * m ≤ (M : ℝ) ^ 2 := by nlinarith
  have hsquare := mul_le_mul_of_nonneg_left hMm (by positivity : 0 ≤ 2 * θ ^ 2)
  have hquot : 2 * θ ^ 2 * (M : ℝ) ≤ 2 * (θ * M) ^ 2 / m := by
    apply (le_div_iff₀ hmpos).mpr
    nlinarith
  have h := hscale.trans hquot
  convert neg_le_neg h using 1 <;> ring

end SingletonTransfer.Regularity.SplitSizeBounds
