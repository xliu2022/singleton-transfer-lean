module

public import Mathlib.Algebra.Order.Ring.GeomSum
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Scalar estimates for optimal palette weights

The correction and threshold are the manuscript's A and gamma. The first
estimate uses a finite geometric sum. The second combines the two collision
moments with their exact coefficients.
-/

@[expose] public section

namespace SingletonTransfer.MomentBounds

open scoped BigOperators

def correction (k : ℕ) : ℝ :=
  3 * (k : ℝ) * ((k.choose 3 : ℝ) + (k.choose 4 : ℝ)) + 1

noncomputable def threshold (k : ℕ) (q : ℝ) : ℝ :=
  1 - (k.choose 2 : ℝ) / q + correction k / q ^ 2

theorem one_le_correction (k : ℕ) : 1 ≤ correction k := by
  unfold correction
  have h : (0 : ℝ) ≤ 3 * (k : ℝ) * ((k.choose 3 : ℝ) + (k.choose 4 : ℝ)) :=
    by positivity
  linarith

theorem correction_pos (k : ℕ) : 0 < correction k :=
  lt_of_lt_of_le (by norm_num) (one_le_correction k)

theorem two_mul_choose_two (k : ℕ) :
    2 * (k.choose 2 : ℝ) = (k : ℝ) * ((k - 1 : ℕ) : ℝ) := by
  cases k with
  | zero => norm_num
  | succ k =>
    have h := Nat.add_one_mul_choose_eq k 1
    simp only [Nat.choose_one_right, Nat.reduceAdd] at h
    have h' : 2 * (k + 1).choose 2 = (k + 1) * k := by omega
    exact_mod_cast h'

theorem q_pos_of_pair_bound {k : ℕ} (hk : 2 ≤ k) {q : ℝ}
    (hq : 2 * (k.choose 2 : ℝ) ≤ q) : 0 < q := by
  have hc : (0 : ℝ) < k.choose 2 := Nat.cast_pos.mpr (Nat.choose_pos hk)
  linarith

theorem threshold_gt_half {k : ℕ} (hk : 2 ≤ k) {q : ℝ}
    (hq : 2 * (k.choose 2 : ℝ) ≤ q) : (1 / 2 : ℝ) < threshold k q := by
  have hqpos := q_pos_of_pair_bound hk hq
  have hc : (k.choose 2 : ℝ) / q ≤ 1 / 2 :=
    (div_le_iff₀ hqpos).mpr (by linarith)
  have ha : 0 < correction k / q ^ 2 := div_pos (correction_pos k) (sq_pos_of_pos hqpos)
  unfold threshold
  linarith

/-- A finite geometric sum gives the strict half-derivative estimate. -/
theorem half_mul_lt_one_sub_pow {r : ℕ} (hr : 0 < r) {m : ℝ}
    (hm : 0 < m) (hm1 : m ≤ 1) (hpow : (1 / 2 : ℝ) < (1 - m) ^ r) :
    (r : ℝ) * m / 2 < 1 - (1 - m) ^ r := by
  have ha0 : 0 ≤ 1 - m := by linarith
  have ha1 : 1 - m ≤ 1 := by linarith
  have hs : (r : ℝ) * (1 - m) ^ r ≤ ∑ i ∈ Finset.range r, (1 - m) ^ i := by
    simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using
      (Finset.sum_le_sum (fun i (hi : i ∈ Finset.range r) =>
        pow_le_pow_of_le_one ha0 ha1 (Nat.le_of_lt (Finset.mem_range.mp hi))))
  have hgeom := geom_sum_mul_neg (1 - m) r
  have hsum := mul_le_mul_of_nonneg_right hs (le_of_lt hm)
  have hrm : 0 < (r : ℝ) * m := mul_pos (Nat.cast_pos.mpr hr) hm
  have hstrict := mul_lt_mul_of_pos_left hpow hrm
  nlinarith only [hgeom, hsum, hstrict]

/-- The manuscript's maximum-weight estimate, with a real parameter q. -/
theorem max_weight_numeric {k : ℕ} (hk : 3 ≤ k) {q m L : ℝ}
    (hq : 2 * (k.choose 2 : ℝ) ≤ q)
    (hm : 0 ≤ m) (hm1 : m ≤ 1)
    (hdensity : threshold k q < L)
    (hpower : L ≤ (1 - m) ^ (k - 1)) : m < (k : ℝ) / q := by
  have hqpos := q_pos_of_pair_bound (by omega : 2 ≤ k) hq
  by_cases hmpos : 0 < m
  · have hr : 0 < k - 1 := by omega
    have hhalf : (1 / 2 : ℝ) < (1 - m) ^ (k - 1) :=
      (threshold_gt_half (by omega : 2 ≤ k) hq).trans_le (hdensity.le.trans hpower)
    have hleft := half_mul_lt_one_sub_pow hr hmpos hm1 hhalf
    have ha : 0 < correction k / q ^ 2 :=
      div_pos (correction_pos k) (sq_pos_of_pos hqpos)
    have hright : 1 - (1 - m) ^ (k - 1) < (k.choose 2 : ℝ) / q := by
      unfold threshold at hdensity
      linarith
    have hmul := (lt_div_iff₀ hqpos).mp (hleft.trans hright)
    have hchoose := two_mul_choose_two k
    have hprod : ((k - 1 : ℕ) : ℝ) * (m * q) <
        ((k - 1 : ℕ) : ℝ) * (k : ℝ) := by nlinarith only [hmul, hchoose]
    apply (lt_div_iff₀ hqpos).mpr
    exact (mul_lt_mul_iff_of_pos_left (Nat.cast_pos.mpr hr)).mp hprod
  · have hm0 : m = 0 := le_antisymm (le_of_not_gt hmpos) hm
    rw [hm0]
    exact div_pos (Nat.cast_pos.mpr (by omega)) hqpos

theorem collision_coefficient_pos {k : ℕ} (hk : 2 ≤ k) {q : ℝ}
    (hq : 2 * correction k ≤ q) :
    0 < (k.choose 2 : ℝ) - (correction k - 1) / q := by
  have ha := one_le_correction k
  have hqpos : 0 < q := by linarith
  have hc : (1 : ℝ) ≤ k.choose 2 := by
    exact_mod_cast (Nat.succ_le_iff.mpr (Nat.choose_pos hk))
  have he : (correction k - 1) / q < 1 :=
    (div_lt_iff₀ hqpos).mpr (by linarith)
  linarith

/-- The exact Bonferroni coefficients force the second moment below 1/q. -/
theorem second_moment_numeric {k : ℕ} (hk : 3 ≤ k) {q L S₂ S₃ : ℝ}
    (hq : 2 * correction k ≤ q) (hS₂ : 0 ≤ S₂)
    (hS₂max : S₂ ≤ (k : ℝ) / q)
    (hS₃max : S₃ ≤ (k : ℝ) / q * S₂)
    (hcollision : L ≤ 1 - (k.choose 2 : ℝ) * S₂ +
      3 * (k.choose 3 : ℝ) * S₃ + 3 * (k.choose 4 : ℝ) * S₂ ^ 2)
    (hdensity : threshold k q < L) : S₂ < 1 / q := by
  have hqpos : 0 < q := by linarith [correction_pos k]
  have hsquare : S₂ ^ 2 ≤ (k : ℝ) / q * S₂ := by
    nlinarith only [mul_le_mul_of_nonneg_right hS₂max hS₂]
  have hthree := mul_le_mul_of_nonneg_left hS₃max
    (by positivity : 0 ≤ 3 * (k.choose 3 : ℝ))
  have hfour := mul_le_mul_of_nonneg_left hsquare
    (by positivity : 0 ≤ 3 * (k.choose 4 : ℝ))
  have hupper : L ≤ 1 - ((k.choose 2 : ℝ) - (correction k - 1) / q) * S₂ := by
    calc
      L ≤ 1 - (k.choose 2 : ℝ) * S₂ +
          3 * (k.choose 3 : ℝ) * S₃ + 3 * (k.choose 4 : ℝ) * S₂ ^ 2 := hcollision
      _ ≤ 1 - (k.choose 2 : ℝ) * S₂ +
          3 * (k.choose 3 : ℝ) * ((k : ℝ) / q * S₂) +
          3 * (k.choose 4 : ℝ) * ((k : ℝ) / q * S₂) := by
        linarith only [hthree, hfour]
      _ = _ := by unfold correction; ring
  have hcoef := collision_coefficient_pos (by omega : 2 ≤ k) hq
  by_contra hn
  have hlow : 1 / q ≤ S₂ := le_of_not_gt hn
  have hmul := mul_le_mul_of_nonneg_left hlow (le_of_lt hcoef)
  have hstrict : 1 - ((k.choose 2 : ℝ) - (correction k - 1) / q) * (1 / q) <
      threshold k q := by
    have hinv : 0 < 1 / q ^ 2 := by positivity
    unfold threshold
    have heq : 1 - ((k.choose 2 : ℝ) - (correction k - 1) / q) * (1 / q) =
        1 - (k.choose 2 : ℝ) / q + correction k / q ^ 2 - 1 / q ^ 2 := by ring
    rw [heq]
    linarith
  linarith

end SingletonTransfer.MomentBounds
