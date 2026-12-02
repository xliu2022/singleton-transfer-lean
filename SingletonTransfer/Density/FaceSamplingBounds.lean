module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Parameter bounds for independent face colouring

There are `2^(choose(k,k-2)*n^(k-2))` coordinate-test collections, whereas
the bounded-difference tail decays as `exp(-b*n^(k-1))`. An explicit linear
condition on `n` makes their product smaller than one. The same cutoff
absorbs the collision loss from noninjective tuples.
-/

@[expose] public section

namespace SingletonTransfer.FaceSamplingBounds

/-- The number of tests times a face-colouring tail is below one once the
linear coefficient in its logarithm is negative. -/
theorem union_bound_lt_one {k n : ℕ} {b : ℝ}
    (hk : 2 ≤ k) (hn : 0 < n)
    (hlarge : (k.choose (k - 2) : ℝ) * Real.log 2 < b * n) :
    (2 : ℝ) ^ (k.choose (k - 2) * n ^ (k - 2)) *
      Real.exp (-b * (n : ℝ) ^ (k - 1)) < 1 := by
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hp : (0 : ℝ) < (n : ℝ) ^ (k - 2) := pow_pos hnpos _
  have hkpow : k - 1 = (k - 2) + 1 := by omega
  have hnegative : (k.choose (k - 2) : ℝ) * (n : ℝ) ^ (k - 2) * Real.log 2 -
      b * (n : ℝ) ^ (k - 1) < 0 := by
    rw [hkpow, pow_succ]
    have h := mul_pos (sub_pos.mpr hlarge) hp
    nlinarith
  have hexp : (2 : ℝ) ^ (k.choose (k - 2) * n ^ (k - 2)) =
      Real.exp ((k.choose (k - 2) : ℝ) * (n : ℝ) ^ (k - 2) * Real.log 2) := by
    calc
      (2 : ℝ) ^ (k.choose (k - 2) * n ^ (k - 2)) =
          (Real.exp (Real.log 2)) ^ (k.choose (k - 2) * n ^ (k - 2)) := by
        rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      _ = Real.exp ((k.choose (k - 2) * n ^ (k - 2) : ℕ) * Real.log 2) :=
        (Real.exp_nat_mul _ _).symm
      _ = _ := by simp only [Nat.cast_mul, Nat.cast_pow]
  rw [hexp, ← Real.exp_add]
  apply Real.exp_lt_one_iff.mpr
  simpa only [sub_eq_add_neg, neg_mul] using hnegative

/-- A single cutoff makes both the collision loss and the union failure
probability small for every larger host size. -/
theorem eventually_small_failure {k : ℕ} {ε a : ℝ}
    (hk : 2 ≤ k) (hε : 0 < ε) (ha : 0 < a) :
    ∃ M : ℕ, ∀ n : ℕ, M ≤ n →
      0 < n ∧ (k.choose 2 : ℝ) / n ≤ ε / 2 ∧
      (2 : ℝ) ^ (k.choose (k - 2) * n ^ (k - 2)) *
        Real.exp (-(ε ^ 2 / (2 * a ^ 2)) * (n : ℝ) ^ (k - 1)) < 1 := by
  let b : ℝ := ε ^ 2 / (2 * a ^ 2)
  have hb : 0 < b := by dsimp [b]; positivity
  obtain ⟨M, hM⟩ := exists_nat_gt
    (max 1 (max (2 * (k.choose 2 : ℝ) / ε)
      ((k.choose (k - 2) : ℝ) * Real.log 2 / b)))
  refine ⟨M, ?_⟩
  intro n hn
  have hMn : (M : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) < n := (lt_of_le_of_lt (le_max_left _ _) hM).trans_le hMn
  have hnpos : (0 : ℝ) < n := by linarith
  have hnNat : 0 < n := Nat.cast_pos.mp hnpos
  have hcollision : 2 * (k.choose 2 : ℝ) / ε < n :=
    (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hM).trans_le hMn
  have hlinear : (k.choose (k - 2) : ℝ) * Real.log 2 / b < n :=
    (lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hM).trans_le hMn
  refine ⟨hnNat, ?_, ?_⟩
  · apply (div_le_iff₀ hnpos).mpr
    have h := (div_lt_iff₀ hε).mp hcollision
    nlinarith
  · apply union_bound_lt_one hk hnNat
    change (k.choose (k - 2) : ℝ) * Real.log 2 < b * n
    have h := (div_lt_iff₀ hb).mp hlinear
    simpa only [mul_comm] using h

/-- A sufficiently large size exists above every prescribed lower bound. -/
theorem exists_large_size {k : ℕ} {ε a : ℝ}
    (hk : 2 ≤ k) (hε : 0 < ε) (ha : 0 < a) (N : ℕ) :
    ∃ n : ℕ, max N 1 ≤ n ∧
      (k.choose 2 : ℝ) / n ≤ ε / 2 ∧
      (2 : ℝ) ^ (k.choose (k - 2) * n ^ (k - 2)) *
        Real.exp (-(ε ^ 2 / (2 * a ^ 2)) * (n : ℝ) ^ (k - 1)) < 1 := by
  obtain ⟨M, hM⟩ := eventually_small_failure hk hε ha
  let n := max M (max N 1)
  obtain ⟨_, hcollision, hfailure⟩ := hM n (le_max_left _ _)
  exact ⟨n, le_max_right _ _, hcollision, hfailure⟩

/-- The bounded-difference denominator has exactly the required power of
the host size. -/
theorem tail_exponent_eq {k : ℕ} {ε a n : ℝ}
    (hk : 1 ≤ k) (ha : 0 < a) (hn : 0 < n) :
    -2 * (ε * n ^ k / 2) ^ 2 / ((a * n) ^ 2 * n ^ (k - 1)) =
      -(ε ^ 2 / (2 * a ^ 2)) * n ^ (k - 1) := by
  have hkpow : k = (k - 1) + 1 := by omega
  have hnexp : n ^ k = n ^ (k - 1) * n := by
    conv_lhs => rw [hkpow]
    rw [pow_succ]
  rw [hnexp]
  have ha0 : a ≠ 0 := ha.ne'
  have hn0 : n ≠ 0 := hn.ne'
  have hnpow : n ^ (k - 1) ≠ 0 := pow_ne_zero _ hn0
  field_simp

end SingletonTransfer.FaceSamplingBounds
