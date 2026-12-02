module

public import SingletonTransfer.Palette.Weight
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Integer targets for arbitrary finite probability vectors

Take the floor of every prescribed mass and add one on a subset of the
nonintegral coordinates. The resulting targets have exactly the requested
total, preserve zero masses, and differ from each prescribed mass by less
than one. The subsequent bounds express rebalancing costs as half an
integer L1 distance and then as density variation plus rounding.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

open scoped BigOperators

universe u

variable {C : Type u} [Fintype C]

/-- Floors and a subset of the nonintegral coordinates give exact integer
targets. Zero prescribed masses stay zero, including when `N = 0`. -/
theorem exists_prescribed_density_targets_strict
    (p : C → ℝ) (hp : Palette.IsProbabilityWeight p) (N : ℕ) :
    ∃ n : C → ℕ, (∑ i, n i = N) ∧
      (∀ i, |(n i : ℝ) - p i * N| < 1) ∧
      (∀ i, p i * N = 0 → n i = 0) := by
  classical
  let x : C → ℝ := fun i => p i * N
  let a : C → ℕ := fun i => ⌊x i⌋₊
  let S : Finset C := Finset.univ.filter fun i => (a i : ℝ) < x i
  have hx0 (i : C) : 0 ≤ x i := mul_nonneg (hp.1 i) (Nat.cast_nonneg N)
  have ha (i : C) : (a i : ℝ) ≤ x i := Nat.floor_le (hx0 i)
  have hxa (i : C) : x i < (a i : ℝ) + 1 := Nat.lt_floor_add_one (x i)
  have hsumx : ∑ i, x i = (N : ℝ) := by
    dsimp only [x]
    rw [← Finset.sum_mul, hp.2, one_mul]
  have hbase : ∑ i, a i ≤ N := by
    have h : ∑ i, (a i : ℝ) ≤ (N : ℝ) := by
      rw [← hsumx]
      exact Finset.sum_le_sum fun i _ => ha i
    exact_mod_cast h
  have hupper (i : C) : x i ≤ (a i : ℝ) + if i ∈ S then 1 else 0 := by
    by_cases hi : i ∈ S
    · simpa only [hi, ite_true] using (hxa i).le
    · have hnot : ¬ (a i : ℝ) < x i := by simpa only [S, Finset.mem_filter,
        Finset.mem_univ, true_and] using hi
      simpa only [hi, ite_false, add_zero] using le_of_not_gt hnot
  have hbound : (N : ℝ) ≤ (∑ i, a i : ℕ) + S.card := by
    calc
      (N : ℝ) = ∑ i, x i := hsumx.symm
      _ ≤ ∑ i, ((a i : ℝ) + if i ∈ S then 1 else 0) :=
        Finset.sum_le_sum fun i _ => hupper i
      _ = (∑ i, a i : ℕ) + S.card := by simp [Finset.sum_add_distrib]
  have hboundNat : N ≤ (∑ i, a i) + S.card := by exact_mod_cast hbound
  have hrem : N - ∑ i, a i ≤ S.card := by omega
  obtain ⟨R, hRS, hRcard⟩ := Finset.exists_subset_card_eq hrem
  let n : C → ℕ := fun i => a i + if i ∈ R then 1 else 0
  have hn : ∑ i, n i = N := by
    have hRsum : (∑ i : C, if i ∈ R then 1 else 0) = R.card := by simp
    simp only [n, Finset.sum_add_distrib, hRsum, hRcard]
    exact Nat.add_sub_of_le hbase
  refine ⟨n, hn, ?_, ?_⟩
  · intro i
    change |(n i : ℝ) - x i| < 1
    by_cases hi : i ∈ R
    · have hstrict : (a i : ℝ) < x i := (Finset.mem_filter.mp (hRS hi)).2
      simp only [n, hi, ite_true, Nat.cast_add, Nat.cast_one]
      rw [abs_lt]
      constructor <;> linarith [ha i, hxa i]
    · simp only [n, hi, ite_false, Nat.add_zero]
      rw [abs_lt]
      constructor <;> linarith [ha i, hxa i]
  · intro i hi
    have hxi : x i = 0 := hi
    have hai : a i = 0 := by simp only [a, hxi, Nat.floor_zero]
    have hnot : i ∉ R := by
      intro hiR
      have hlt := (Finset.mem_filter.mp (hRS hiR)).2
      simp only [hai, hxi, Nat.cast_zero, lt_self_iff_false] at hlt
    simp only [n, hai, hnot, ite_false, Nat.add_zero]

/-- An arbitrary probability vector has exact integer targets with at most
one point of error in each coordinate. No positivity of `N` is needed. -/
theorem exists_prescribed_density_targets
    (p : C → ℝ) (hp : Palette.IsProbabilityWeight p) (N : ℕ) :
    ∃ n : C → ℕ, (∑ i, n i = N) ∧
      ∀ i, |(n i : ℝ) - p i * N| ≤ 1 := by
  obtain ⟨n, hn, herr, _⟩ := exists_prescribed_density_targets_strict p hp N
  exact ⟨n, hn, fun i => (herr i).le⟩

/-- The total rounding loss is at most the number of colours. -/
theorem sum_prescribed_density_rounding_error_le
    (p : C → ℝ) (n : C → ℕ) (N : ℕ)
    (herr : ∀ i, |(n i : ℝ) - p i * N| ≤ 1) :
    ∑ i, |(n i : ℝ) - p i * N| ≤ Fintype.card C := by
  calc
    _ ≤ ∑ _i : C, (1 : ℝ) := Finset.sum_le_sum fun i _ => herr i
    _ = _ := by simp

/-- Equal integer totals identify the surplus with half the L1 distance.
This is the exact cost supplied by deterministic label rebalancing. -/
theorem sum_nat_sub_eq_half_sum_abs (m n : C → ℕ)
    (htotal : ∑ i, m i = ∑ i, n i) :
    ((∑ i, (m i - n i) : ℕ) : ℝ) =
      (1 / 2 : ℝ) * ∑ i, |(m i : ℝ) - n i| := by
  have hpoint (i : C) : 2 * ((m i - n i : ℕ) : ℝ) =
      |(m i : ℝ) - n i| + ((m i : ℝ) - n i) := by
    by_cases hi : n i ≤ m i
    · rw [Nat.cast_sub hi, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hi))]
      ring
    · have hmi : m i ≤ n i := Nat.le_of_lt (Nat.lt_of_not_ge hi)
      rw [Nat.sub_eq_zero_of_le hmi, Nat.cast_zero,
        abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr hmi))]
      ring
  have hsum := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ)
    rfl (fun i _ => hpoint i)
  have hz : (∑ i, (m i : ℝ)) - ∑ i, (n i : ℝ) = 0 := by
    rw [← Nat.cast_sum, ← Nat.cast_sum, htotal, sub_self]
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib] at hsum
  rw [hz, add_zero, ← Nat.cast_sum] at hsum
  linarith

/-- Rounding costs at most half the number of colours beyond the L1
distance to the prescribed real masses. -/
theorem half_sum_abs_sub_le_prescribed_mass
    (m n : C → ℕ) (p : C → ℝ) (N : ℕ)
    (herr : ∀ i, |(n i : ℝ) - p i * N| ≤ 1) :
    (1 / 2 : ℝ) * ∑ i, |(m i : ℝ) - n i| ≤
      (1 / 2 : ℝ) * ∑ i, |(m i : ℝ) - p i * N| + Fintype.card C / 2 := by
  have hpoint (i : C) : |(m i : ℝ) - n i| ≤ |(m i : ℝ) - p i * N| + 1 := by
    have hi := herr i
    rw [abs_sub_comm (n i : ℝ) (p i * N)] at hi
    exact (abs_sub_le (m i : ℝ) (p i * N) (n i : ℝ)).trans
      (add_le_add le_rfl hi)
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => hpoint i
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one] at hs
  linarith

/-- Normalizing the old masses gives the density-variation plus rounding
bound, also for a zero total. -/
theorem half_sum_abs_sub_le_prescribed_density
    (m n : C → ℕ) (p : C → ℝ) {N : ℕ} (hm : ∑ i, m i = N)
    (herr : ∀ i, |(n i : ℝ) - p i * N| ≤ 1) :
    (1 / 2 : ℝ) * ∑ i, |(m i : ℝ) - n i| ≤
      ((N : ℝ) / 2) * ∑ i, |(m i : ℝ) / N - p i| + Fintype.card C / 2 := by
  have hmass := half_sum_abs_sub_le_prescribed_mass m n p N herr
  have hid : ∑ i, |(m i : ℝ) - p i * N| =
      (N : ℝ) * ∑ i, |(m i : ℝ) / N - p i| := by
    by_cases hN : N = 0
    · have hm0 (i : C) : m i = 0 := by
        have hi : m i ≤ ∑ j, m j :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        rw [hm, hN] at hi
        exact Nat.eq_zero_of_le_zero hi
      simp only [hN, hm0, Nat.cast_zero, mul_zero, sub_self, abs_zero,
        Finset.sum_const_zero, zero_mul]
    · have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
      have hpoint (i : C) : |(m i : ℝ) - p i * N| =
          (N : ℝ) * |(m i : ℝ) / N - p i| := by
        have heq : (m i : ℝ) - p i * N = ((m i : ℝ) / N - p i) * N := by
          rw [sub_mul, div_mul_cancel₀ _ hNR]
        rw [heq, abs_mul,
          abs_of_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N), mul_comm]
      simp only [hpoint, Finset.mul_sum]
  rw [hid] at hmass
  nlinarith only [hmass]

/-- The actual integer surplus has the same density-variation and rounding
bound when both integer vectors have the prescribed total. -/
theorem sum_nat_sub_le_prescribed_density
    (m n : C → ℕ) (p : C → ℝ) {N : ℕ}
    (hm : ∑ i, m i = N) (hn : ∑ i, n i = N)
    (herr : ∀ i, |(n i : ℝ) - p i * N| ≤ 1) :
    ((∑ i, (m i - n i) : ℕ) : ℝ) ≤
      ((N : ℝ) / 2) * ∑ i, |(m i : ℝ) / N - p i| + Fintype.card C / 2 := by
  rw [sum_nat_sub_eq_half_sum_abs m n (hm.trans hn.symm)]
  exact half_sum_abs_sub_le_prescribed_density m n p hm herr

/-- Choose the exact targets together with the edit-cost estimate needed
to rebalance an actual old colour vector. -/
theorem exists_prescribed_density_targets_with_cost
    (p : C → ℝ) (hp : Palette.IsProbabilityWeight p)
    (m : C → ℕ) {N : ℕ} (hm : ∑ i, m i = N) :
    ∃ n : C → ℕ, (∑ i, n i = N) ∧
      (∀ i, |(n i : ℝ) - p i * N| ≤ 1) ∧
      ((∑ i, (m i - n i) : ℕ) : ℝ) ≤
        ((N : ℝ) / 2) * ∑ i, |(m i : ℝ) / N - p i| + Fintype.card C / 2 := by
  obtain ⟨n, hn, herr⟩ := exists_prescribed_density_targets p hp N
  exact ⟨n, hn, herr, sum_nat_sub_le_prescribed_density m n p hm hn herr⟩

end SingletonTransfer.Regularity
