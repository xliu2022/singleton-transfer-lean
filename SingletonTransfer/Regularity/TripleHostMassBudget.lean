module

public import SingletonTransfer.Regularity.RetainedPairEditBudget
public import Mathlib.Data.Nat.Choose.Cast

/-!
# Uniform original-host mass of retained crossing triples

For at least three equal child classes, the ordered crossing-triple
fraction is at least `2/9` of the cube of the retained vertex fraction.
The constant is sharp when there are exactly three child classes. An
average family-energy increment therefore gives a fixed-host increment
which does not decay with the number of child classes.
-/

@[expose] public section

namespace SingletonTransfer.Regularity

/-- At three or more classes, the normalized number of crossing triples
is bounded below uniformly. Equality holds at exactly three classes. -/
theorem six_choose_three_lower_bound {t : ℕ} (ht : 3 ≤ t) :
    (2 / 9 : ℝ) * (t : ℝ) ^ 3 ≤ 6 * (t.choose 3 : ℝ) := by
  have ht' : (3 : ℝ) ≤ t := by exact_mod_cast ht
  have htwo : 2 ≤ t := by omega
  have hpoly : 6 * (t.choose 3 : ℝ) =
      (t : ℝ) * ((t : ℝ) - 1) * ((t : ℝ) - 2) := by
    have hd := congrArg (fun n : ℕ => (n : ℝ))
      (Nat.descFactorial_eq_factorial_mul_choose t 3)
    rw [show 3 = 2 + 1 by rfl, Nat.descFactorial_succ] at hd
    simp only [Nat.cast_mul, Nat.cast_sub htwo, Nat.cast_ofNat,
      Nat.cast_descFactorial_two] at hd
    norm_num only [Nat.factorial, Nat.cast_mul, Nat.cast_ofNat] at hd
    nlinarith only [hd]
  have hfactor : 0 ≤ (t : ℝ) * ((t : ℝ) - 3) * (7 * (t : ℝ) - 6) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) (by linarith)
  rw [hpoly]
  nlinarith only [hfactor]

/-- The retained count is used on the original host denominator. No bound
on the number of child classes appears in the resulting positive floor. -/
theorem triple_crossing_mass_lower_bound {t h N : ℕ}
    (ht : 3 ≤ t) (hN : 0 < N) {ρ : ℝ} (hρ : ρ ≤ 1)
    (hretained : (1 - ρ) * (N : ℝ) ≤ (t : ℝ) * h) :
    (2 / 9 : ℝ) * (1 - ρ) ^ 3 ≤
      6 * (t.choose 3 : ℝ) * ((h : ℝ) / N) ^ 3 := by
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hratio : 1 - ρ ≤ (t : ℝ) * ((h : ℝ) / N) := by
    rw [← mul_div_assoc]
    exact (le_div_iff₀ hNp).mpr hretained
  have hpower := pow_le_pow_left₀ (sub_nonneg.mpr hρ) hratio 3
  calc
    (2 / 9 : ℝ) * (1 - ρ) ^ 3 ≤
        (2 / 9 : ℝ) * ((t : ℝ) * ((h : ℝ) / N)) ^ 3 :=
      mul_le_mul_of_nonneg_left hpower (by norm_num)
    _ = ((2 / 9 : ℝ) * (t : ℝ) ^ 3) * ((h : ℝ) / N) ^ 3 := by
      rw [mul_pow]
      ring
    _ ≤ 6 * (t.choose 3 : ℝ) * ((h : ℝ) / N) ^ 3 :=
      mul_le_mul_of_nonneg_right (six_choose_three_lower_bound ht)
        (pow_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _)

/-- Actual retained and discarded vertex counts directly give the same
uniform crossing-triple mass lower bound. -/
theorem triple_crossing_mass_lower_bound_of_discard {t h N E : ℕ}
    (ht : 3 ≤ t) (hN : 0 < N) (hsum : t * h + E = N)
    {ρ : ℝ} (hρ : ρ ≤ 1) (hdiscard : (E : ℝ) ≤ ρ * N) :
    (2 / 9 : ℝ) * (1 - ρ) ^ 3 ≤
      6 * (t.choose 3 : ℝ) * ((h : ℝ) / N) ^ 3 := by
  apply triple_crossing_mass_lower_bound ht hN hρ
  simpa only [Nat.cast_mul] using retained_count_lower_bound hsum hdiscard

/-- A strict average family increment converts to a strict increment for
the fixed original-host potential, with no loss depending on `t`. -/
theorem triple_host_gain_of_average_family_gap {t h N : ℕ}
    (ht : 3 ≤ t) (hh : 0 < h) (hN : 0 < N)
    {ρ δ gap : ℝ} (hρ : ρ ≤ 1)
    (hretained : (1 - ρ) * (N : ℝ) ≤ (t : ℝ) * h)
    (hgap : δ ^ 2 * (t.choose 3 : ℝ) < gap) :
    δ ^ 2 * (2 / 9 : ℝ) * (1 - ρ) ^ 3 <
      (6 * (h : ℝ) ^ 3 / (N : ℝ) ^ 3) * gap := by
  have hcoefficient : 0 < 6 * (h : ℝ) ^ 3 / (N : ℝ) ^ 3 :=
    div_pos (mul_pos (by norm_num) (pow_pos (Nat.cast_pos.mpr hh) _))
      (pow_pos (Nat.cast_pos.mpr hN) _)
  calc
    δ ^ 2 * (2 / 9 : ℝ) * (1 - ρ) ^ 3 =
        δ ^ 2 * ((2 / 9 : ℝ) * (1 - ρ) ^ 3) := by ring
    _ ≤ δ ^ 2 * (6 * (t.choose 3 : ℝ) * ((h : ℝ) / N) ^ 3) :=
      mul_le_mul_of_nonneg_left
        (triple_crossing_mass_lower_bound ht hN hρ hretained) (sq_nonneg δ)
    _ = (6 * (h : ℝ) ^ 3 / (N : ℝ) ^ 3) * (δ ^ 2 * (t.choose 3 : ℝ)) := by
      rw [div_pow]
      ring
    _ < (6 * (h : ℝ) ^ 3 / (N : ℝ) ^ 3) * gap :=
      mul_lt_mul_of_pos_left hgap hcoefficient

/-- The fixed-host increment is strictly positive for a positive source
tolerance and a discarded fraction strictly below one. -/
theorem triple_host_gain_floor_pos {δ ρ : ℝ} (hδ : 0 < δ) (hρ : ρ < 1) :
    0 < δ ^ 2 * (2 / 9 : ℝ) * (1 - ρ) ^ 3 :=
  mul_pos (mul_pos (sq_pos_of_pos hδ) (by norm_num))
    (pow_pos (sub_pos.mpr hρ) _)

end SingletonTransfer.Regularity
