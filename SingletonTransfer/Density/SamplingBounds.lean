module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! Elementary parameter bounds for sampling codegrees. -/

@[expose] public section

namespace SingletonTransfer.SamplingBounds

/-- A cubic Taylor term is enough to beat the quadratic union bound. -/
theorem quadratic_exp_tail {ε m : ℝ} (he : 0 < ε) (hm : 0 < m) :
    m ^ 2 * Real.exp (- ε ^ 2 * m / 2) ≤ 48 / (ε ^ 6 * m) := by
  have ht : (ε ^ 2 * m / 2) ^ 3 / 6 ≤ Real.exp (ε ^ 2 * m / 2) := by
    simpa [Nat.factorial] using Real.pow_div_factorial_le_exp (ε ^ 2 * m / 2)
      (show 0 ≤ ε ^ 2 * m / 2 by positivity) 3
  have hexp : 0 < Real.exp (ε ^ 2 * m / 2) := Real.exp_pos _
  have hden : 0 < ε ^ 6 * m := by positivity
  rw [show - ε ^ 2 * m / 2 = -(ε ^ 2 * m / 2) by ring, Real.exp_neg]
  rw [← div_eq_mul_inv, div_le_div_iff₀ hexp hden]
  nlinarith [ht]

/-- The loss of the two conditioned coordinates fits inside half the error. -/
theorem pair_parameters {ε m : ℝ} (he : 0 < ε) (he1 : ε ≤ 1)
    (hm : 4 / ε ≤ m) : 4 ≤ m ∧ ε * m / 2 ≤ ε * m - 2 := by
  have hmpos : 0 < m := (div_pos (by norm_num) he).trans_le hm
  have hfour : 4 ≤ m * ε := (div_le_iff₀ he).mp hm
  have hmul : 0 ≤ m * (1 - ε) := mul_nonneg hmpos.le (sub_nonneg.mpr he1)
  constructor <;> nlinarith

/-- A deficient full sample has a substantial deficit among the unconditioned coordinates. -/
theorem pair_mean_margin {a p ε m c : ℝ} (ha1 : a ≤ 1) (hpa : a ≤ p)
    (he : 0 < ε) (he1 : ε ≤ 1) (hm : 4 / ε ≤ m)
    (hc : c < (a - ε) * m) : ε * m / 2 ≤ (m - 2) * p - c := by
  obtain ⟨hm4,hehalf⟩ := pair_parameters he he1 hm
  have hmul : 0 ≤ (m - 2) * (p - a) := mul_nonneg (by linarith) (sub_nonneg.mpr hpa)
  nlinarith

/-- Hoeffding for the remaining `m-2` coordinates gives the stated pair tail. -/
theorem pair_tail_exponent {ε m : ℝ} (he : 0 < ε) (he1 : ε ≤ 1)
    (hm : 4 / ε ≤ m) :
    Real.exp (-2 * (ε * m / 2) ^ 2 / (m - 2)) ≤
      Real.exp (-ε ^ 2 * m / 2) := by
  obtain ⟨hm4,_⟩ := pair_parameters he he1 hm
  have hm2 : 0 < m - 2 := by linarith
  apply Real.exp_le_exp.mpr
  apply (div_le_iff₀ hm2).mpr
  have hmul : 0 ≤ ε ^ 2 * m := mul_nonneg (sq_nonneg ε) (by linarith)
  nlinarith

/-- The sample size depends only on the error; the host cutoff may then depend
on the chosen sample size. All later larger hosts satisfy the same bound. -/
theorem eventually_small_failure {ε : ℝ} (he : 0 < ε) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      0 < n ∧ 4 / ε ≤ (m : ℝ) ∧
      (m : ℝ) ^ 2 * (Real.exp (- ε ^ 2 * (m : ℝ) / 2) + 1 / (n : ℝ)) < 1 := by
  obtain ⟨M,hM⟩ := exists_nat_gt (max (4 / ε) (192 / ε ^ 6))
  refine ⟨M, ?_⟩
  intro m hm
  have hMm : (M : ℝ) ≤ m := by exact_mod_cast hm
  have hm4 : 4 / ε < (m : ℝ) := (lt_of_le_of_lt (le_max_left _ _) hM).trans_le hMm
  have hm192 : 192 / ε ^ 6 < (m : ℝ) :=
    (lt_of_le_of_lt (le_max_right _ _) hM).trans_le hMm
  have hmpos : 0 < (m : ℝ) := (div_pos (by norm_num) he).trans hm4
  have he6 : 0 < ε ^ 6 := pow_pos he _
  have hden : 0 < ε ^ 6 * (m : ℝ) := mul_pos he6 hmpos
  have hlarge : 192 < ε ^ 6 * (m : ℝ) := by
    have h := (div_lt_iff₀ he6).mp hm192
    simpa [mul_comm] using h
  have htail : (m : ℝ)^2 * Real.exp (-ε^2 * (m : ℝ) / 2) < 1 / 4 := by
    apply (quadratic_exp_tail he hmpos).trans_lt
    apply (div_lt_iff₀ hden).mpr
    linarith
  refine ⟨4*m*m+1, ?_⟩
  intro n hn
  have hn' : 4 * (m : ℝ) * m + 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hnpos : 0 < (n : ℝ) := by nlinarith [sq_nonneg (m : ℝ)]
  have hnNat : 0 < n := by exact_mod_cast hnpos
  have hcollision : (m : ℝ)^2 / (n : ℝ) < 1 / 4 := by
    apply (div_lt_iff₀ hnpos).mpr
    nlinarith
  refine ⟨hnNat, hm4.le, ?_⟩
  calc
    (m : ℝ)^2 * (Real.exp (-ε^2 * (m : ℝ) / 2) + 1 / (n : ℝ)) =
      (m : ℝ)^2 * Real.exp (-ε^2 * (m : ℝ) / 2) + (m : ℝ)^2 / (n : ℝ) := by ring
    _ < 1 := by linarith

end SingletonTransfer.SamplingBounds
