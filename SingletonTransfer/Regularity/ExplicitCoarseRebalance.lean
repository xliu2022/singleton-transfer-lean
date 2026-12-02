module

public import SingletonTransfer.Regularity.CoarseRebalanceParameters

/-! The source tolerance and numerical budgets with their actual explicit formula. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Regularity

open scoped BigOperators
open FacePartition

def coarseRebalanceTolerance (c : ℕ) (γ ρ : ℝ) : ℝ :=
  min (γ^2/(8*((c : ℝ)+1)^2)) (γ^2*ρ/(8*((c : ℝ)+1)))

theorem explicit_coarse_rebalance_parameters (c k : ℕ) (hk : 1 ≤ k)
    {γ ν ρcoarse : ℝ} (hγ : 0 < γ) (hν : 0 < ν) (hρcoarse : 0 < ρcoarse) :
    let δ := coarseRebalanceTolerance c γ ρcoarse
    0 < δ ∧
      ∀ L : ℕ, ∃ ρfine : ℝ, 0 < ρfine ∧
        (L : ℝ) * ρfine ≤ γ ^ 2 * ρcoarse / 8 ∧
        ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
          (L : ℝ) ≤ γ ^ 2 * ρcoarse * (n : ℝ) ^ k / 8 ∧
          (c : ℝ) * L / 2 ≤ ν * (n : ℝ) ^ k / 2 ∧
          ∀ m : ℝ, ρcoarse * (n : ℝ) ^ k ≤ m →
            ((c : ℝ) * ((c : ℝ) + 1) * δ + (c : ℝ) * δ) * m +
              ((c : ℝ) * δ + (L : ℝ) * ρfine) * (n : ℝ) ^ k + L ≤ γ ^ 2 * m := by
  let A : ℝ := ((c : ℝ) + 1) ^ 2
  have hc1 : 0 < (c : ℝ) + 1 := by positivity
  have hA : 0 < A := sq_pos_of_pos hc1
  let δ : ℝ := min (γ ^ 2 / (8 * A)) (γ ^ 2 * ρcoarse / (8 * ((c : ℝ) + 1)))
  have hδ : 0 < δ := lt_min
    (div_pos (sq_pos_of_pos hγ) (by positivity))
    (div_pos (mul_pos (sq_pos_of_pos hγ) hρcoarse) (by positivity))
  have hδA : δ * (8 * A) ≤ γ ^ 2 :=
    (le_div_iff₀ (by positivity : 0 < 8 * A)).mp (min_le_left _ _)
  have hδρ : δ * (8 * ((c : ℝ) + 1)) ≤ γ ^ 2 * ρcoarse :=
    (le_div_iff₀ (by positivity : 0 < 8 * ((c : ℝ) + 1))).mp (min_le_right _ _)
  have hK : (c : ℝ) * ((c : ℝ) + 1) * δ + (c : ℝ) * δ ≤ γ ^ 2 / 8 := by
    have hid : (c : ℝ) * ((c : ℝ) + 1) * δ + (c : ℝ) * δ + δ = A * δ := by
      dsimp only [A]
      ring
    nlinarith only [hδA, hid, hδ]
  have hbad : (c : ℝ) * δ ≤ γ ^ 2 * ρcoarse / 8 := by
    nlinarith only [hδρ, hδ]
  refine ⟨hδ, ?_⟩
  intro L
  let β : ℝ := γ ^ 2 * ρcoarse / 8
  have hβ : 0 < β := div_pos (mul_pos (sq_pos_of_pos hγ) hρcoarse) (by norm_num)
  let ρfine : ℝ := β / ((L : ℝ) + 1)
  have hL1 : 0 < (L : ℝ) + 1 := by positivity
  have hρfine : 0 < ρfine := div_pos hβ hL1
  have hsmall : (L : ℝ) * ρfine ≤ β := by
    calc
      (L : ℝ) * ρfine ≤ ((L : ℝ) + 1) * ρfine :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hρfine.le
      _ = β := by
        rw [mul_comm]
        exact div_mul_cancel₀ _ hL1.ne'
  obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (max ((L : ℝ) / β) ((c : ℝ) * L / ν)))
  have hN1 : (1 : ℝ) < N := (lt_of_le_of_lt (le_max_left _ _) hN)
  have hNpos : 0 < N := Nat.cast_pos.mp (zero_lt_one.trans hN1)
  refine ⟨ρfine, hρfine, hsmall, N, hNpos, ?_⟩
  intro n hn
  have hNn : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
  have hn1 : (1 : ℝ) < n := hN1.trans_le hNn
  have hpow : (n : ℝ) ≤ (n : ℝ) ^ k := le_self_pow₀ hn1.le (by omega)
  have hnpow : 0 ≤ (n : ℝ) ^ k := pow_nonneg (Nat.cast_nonneg n) k
  have hLn : (L : ℝ) / β < n :=
    (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hN).trans_le hNn
  have hcLn : (c : ℝ) * L / ν < n :=
    (lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hN).trans_le hNn
  have hround : (L : ℝ) ≤ β * (n : ℝ) ^ k := by
    have hlinear : (L : ℝ) ≤ β * n := by
      simpa only [mul_comm] using ((div_lt_iff₀ hβ).mp hLn).le
    exact hlinear.trans (mul_le_mul_of_nonneg_left hpow hβ.le)
  have hroundEdit : (c : ℝ) * L / 2 ≤ ν * (n : ℝ) ^ k / 2 := by
    have hlinear : (c : ℝ) * L ≤ ν * n := by
      simpa only [mul_comm] using ((div_lt_iff₀ hν).mp hcLn).le
    have hp := hlinear.trans (mul_le_mul_of_nonneg_left hpow hν.le)
    linarith only [hp]
  refine ⟨?_, hroundEdit, ?_⟩
  · simpa only [β, div_mul_eq_mul_div] using hround
  · intro m hm
    have hm0 : 0 ≤ m := (mul_nonneg hρcoarse.le hnpow).trans hm
    have hbadsmall : (c : ℝ) * δ + (L : ℝ) * ρfine ≤ 2 * β := by
      have hbad' : (c : ℝ) * δ ≤ β := hbad
      linarith only [hbad', hsmall]
    calc
      _ ≤ γ ^ 2 / 8 * m + (2 * β) * (n : ℝ) ^ k + β * (n : ℝ) ^ k :=
        add_le_add
          (add_le_add (mul_le_mul_of_nonneg_right hK hm0)
            (mul_le_mul_of_nonneg_right hbadsmall hnpow)) hround
      _ = γ ^ 2 / 8 * m + (3 * γ ^ 2 / 8) * (ρcoarse * (n : ℝ) ^ k) := by
        dsimp only [β]
        ring
      _ ≤ γ ^ 2 / 8 * m + (3 * γ ^ 2 / 8) * m :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hm (by positivity))
      _ ≤ γ ^ 2 * m := by nlinarith only [mul_nonneg (sq_nonneg γ) hm0]


end SingletonTransfer.Regularity
