module

public import SingletonTransfer.Regularity.TripleHostMassBudget
public import SingletonTransfer.Weighted.EmpiricalSampling

/-!
# Crossing mass and fixed-host energy gains at arbitrary rank

The actual ordered crossing fraction is bounded below by one half when
the number of equal classes is at least twice the pair-collision count.
The resulting original-host energy gain depends on rank and retained
volume, but not on the number of current classes or their alphabets.
-/

@[expose] public section

namespace SingletonTransfer.Regularity

/-- The elementary collision estimate supplies a uniform lower bound at
every rank, including ranks zero and one. -/
theorem factorial_choose_half_lower_bound {k t : ℕ} (ht : 0 < t)
    (hcollision : 2 * k.choose 2 ≤ t) :
    (1 / 2 : ℝ) * (t : ℝ) ^ k ≤ (k.factorial : ℝ) * (t.choose k : ℝ) := by
  have htR : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have hcollisionR : 2 * (k.choose 2 : ℝ) ≤ t := by exact_mod_cast hcollision
  have hratio : (k.choose 2 : ℝ) / t ≤ 1 / 2 := by
    apply (div_le_iff₀ htR).mpr
    linarith only [hcollisionR]
  have hcount := WeightedKernel.one_sub_choose_div_le_descFactorial_div_pow ht k
  have hhalf : (1 / 2 : ℝ) ≤ (t.descFactorial k : ℝ) / (t : ℝ) ^ k := by
    linarith only [hcount, hratio]
  have hmul := (le_div_iff₀ (pow_pos htR k)).mp hhalf
  simpa only [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul] using hmul

/-- A genuine retained-volume estimate gives a crossing-mass lower bound
with the fixed original-host denominator. -/
theorem rank_crossing_mass_lower_bound {k t h N : ℕ}
    (ht : 0 < t) (hcollision : 2 * k.choose 2 ≤ t) (hN : 0 < N)
    {ρ : ℝ} (hρ : ρ ≤ 1)
    (hretained : (1 - ρ) * (N : ℝ) ≤ (t : ℝ) * h) :
    (1 / 2 : ℝ) * (1 - ρ) ^ k ≤
      (k.factorial : ℝ) * (t.choose k : ℝ) * ((h : ℝ) / N) ^ k := by
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hratio : 1 - ρ ≤ (t : ℝ) * ((h : ℝ) / N) := by
    rw [← mul_div_assoc]
    exact (le_div_iff₀ hNp).mpr hretained
  have hpower := pow_le_pow_left₀ (sub_nonneg.mpr hρ) hratio k
  calc
    (1 / 2 : ℝ) * (1 - ρ) ^ k ≤
        (1 / 2 : ℝ) * ((t : ℝ) * ((h : ℝ) / N)) ^ k :=
      mul_le_mul_of_nonneg_left hpower (by norm_num)
    _ = ((1 / 2 : ℝ) * (t : ℝ) ^ k) * ((h : ℝ) / N) ^ k := by
      rw [mul_pow]
      ring
    _ ≤ (k.factorial : ℝ) * (t.choose k : ℝ) * ((h : ℝ) / N) ^ k :=
      mul_le_mul_of_nonneg_right (factorial_choose_half_lower_bound ht hcollision)
        (pow_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _)

/-- Actual retained and discarded cardinalities imply the same floor. -/
theorem rank_crossing_mass_lower_bound_of_discard {k t h N E : ℕ}
    (ht : 0 < t) (hcollision : 2 * k.choose 2 ≤ t) (hN : 0 < N)
    (hsum : t * h + E = N) {ρ : ℝ} (hρ : ρ ≤ 1)
    (hdiscard : (E : ℝ) ≤ ρ * N) :
    (1 / 2 : ℝ) * (1 - ρ) ^ k ≤
      (k.factorial : ℝ) * (t.choose k : ℝ) * ((h : ℝ) / N) ^ k := by
  apply rank_crossing_mass_lower_bound ht hcollision hN hρ
  simpa only [Nat.cast_mul] using retained_count_lower_bound hsum hdiscard

/-- A strict average family-energy increment gives a uniform strict
original-host increment at every rank. -/
theorem rank_host_gain_of_average_family_gap {k t h N : ℕ}
    (ht : 0 < t) (hcollision : 2 * k.choose 2 ≤ t)
    (hh : 0 < h) (hN : 0 < N) {ρ δ gap : ℝ} (hρ : ρ ≤ 1)
    (hretained : (1 - ρ) * (N : ℝ) ≤ (t : ℝ) * h)
    (hgap : δ ^ 2 * (t.choose k : ℝ) < gap) :
    δ ^ 2 * (1 / 2 : ℝ) * (1 - ρ) ^ k <
      ((k.factorial : ℝ) * (h : ℝ) ^ k / (N : ℝ) ^ k) * gap := by
  have hcoefficient : 0 < (k.factorial : ℝ) * (h : ℝ) ^ k / (N : ℝ) ^ k :=
    div_pos (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos k))
      (pow_pos (Nat.cast_pos.mpr hh) _)) (pow_pos (Nat.cast_pos.mpr hN) _)
  calc
    δ ^ 2 * (1 / 2 : ℝ) * (1 - ρ) ^ k =
        δ ^ 2 * ((1 / 2 : ℝ) * (1 - ρ) ^ k) := by ring
    _ ≤ δ ^ 2 * ((k.factorial : ℝ) * (t.choose k : ℝ) * ((h : ℝ) / N) ^ k) :=
      mul_le_mul_of_nonneg_left
        (rank_crossing_mass_lower_bound ht hcollision hN hρ hretained) (sq_nonneg δ)
    _ = ((k.factorial : ℝ) * (h : ℝ) ^ k / (N : ℝ) ^ k) *
        (δ ^ 2 * (t.choose k : ℝ)) := by
      rw [div_pow]
      ring
    _ < ((k.factorial : ℝ) * (h : ℝ) ^ k / (N : ℝ) ^ k) * gap :=
      mul_lt_mul_of_pos_left hgap hcoefficient

/-- Half retention leaves a rank-dependent positive gain and no class
count or alphabet dependence. -/
theorem rank_host_gain_of_half_retention {k t h N : ℕ}
    (ht : 0 < t) (hcollision : 2 * k.choose 2 ≤ t)
    (hh : 0 < h) (hN : 0 < N) {δ gap : ℝ}
    (hretained : (1 / 2 : ℝ) * N ≤ (t : ℝ) * h)
    (hgap : δ ^ 2 * (t.choose k : ℝ) < gap) :
    δ ^ 2 * (1 / 2 : ℝ) ^ (k + 1) <
      ((k.factorial : ℝ) * (h : ℝ) ^ k / (N : ℝ) ^ k) * gap := by
  have hg := rank_host_gain_of_average_family_gap ht hcollision hh hN
    (ρ := 1 / 2) (by norm_num) (by norm_num at hretained ⊢; exact hretained) hgap
  norm_num only [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num] at hg
  have heq : δ ^ 2 * (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k =
      δ ^ 2 * (1 / 2 : ℝ) ^ (k + 1) := by
    rw [pow_succ (1 / 2 : ℝ) k]
    ring
  rwa [heq] at hg

/-- The lower bound used in finite stopping is strictly positive. -/
theorem rank_host_gain_floor_pos (k : ℕ) {δ ρ : ℝ} (hδ : 0 < δ) (hρ : ρ < 1) :
    0 < δ ^ 2 * (1 / 2 : ℝ) * (1 - ρ) ^ k :=
  mul_pos (mul_pos (sq_pos_of_pos hδ) (by norm_num))
    (pow_pos (sub_pos.mpr hρ) _)

end SingletonTransfer.Regularity
