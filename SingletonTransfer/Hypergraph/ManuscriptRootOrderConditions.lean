module

public import SingletonTransfer.Hypergraph.ProductRootClosure
public import SingletonTransfer.Palette.GeneralFaceSelectorScalars

/-! # The displayed finite order conditions for manuscript Lemma 4.16

The parameter `m` in this file is `k-3`, so the manuscript's anchor count
`k-2` is `m+1`. All powers and constants below are the original ones.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.KGraph

open InjectionChannel

def manuscriptRootTau : ℝ := 1 / 2 ^ 14
def manuscriptRootNu (m n : ℕ) : ℝ := 2 * ((m + 3 : ℕ) : ℝ) / n
def manuscriptRootPinError (m n : ℕ) : ℝ := 8 * ((m + 3 : ℕ) : ℝ) ^ 2 / n
def manuscriptRootPinMass (m : ℕ) : ℝ := (manuscriptRootTau / 2) ^ (m + 1)

structure ManuscriptRootOrderConditions (m n : ℕ) (r : ℝ) : Prop where
  order : 4 * (m + 3) + 2 ≤ n
  deletion : ((m + 2 : ℕ) : ℝ) / n ≤ r / 4
  collision : ((m + 2).choose 2 : ℝ) / n ≤ r
  heavy_error : manuscriptRootNu m n ≤ (r / 4) ^ (m + 1) / (2 * ((m + 1 : ℕ) : ℝ))
  heavy_square : manuscriptRootNu m n ^ 2 ≤ (r / 4) ^ (m + 2) / 128
  independent_square : manuscriptRootNu m n ^ 2 ≤ r ^ (m + 4) / 20000
  pin_error : manuscriptRootPinError m n ≤ manuscriptRootTau / 4
  pin_linear : (m : ℝ) * manuscriptRootPinError m n ≤ manuscriptRootPinMass m / 8
  pin_square : 32 * manuscriptRootPinError m n ^ 2 / manuscriptRootTau ^ 2 <
    manuscriptRootPinMass m / 8
  tail : (m : ℝ) * manuscriptRootNu m n + 8 * manuscriptRootNu m n ^ 2 / manuscriptRootTau <
    r ^ 3 * manuscriptRootTau ^ m
  root_colours : (m : ℝ) * manuscriptRootNu m n + manuscriptRootNu m n ^ 2 / r <
    (8 * r) ^ (m + 1)
  medium : (m : ℝ) * manuscriptRootNu m n + 4 * manuscriptRootNu m n ^ 2 *
    (1 / (128 * r ^ 2) + 4 / 3) < (128 * r ^ 2) ^ (m + 1)

theorem manuscriptRootTau_pos : 0 < manuscriptRootTau := by norm_num [manuscriptRootTau]

theorem manuscriptRootNu_nonneg (m n : ℕ) : 0 ≤ manuscriptRootNu m n := by
  unfold manuscriptRootNu
  positivity

theorem manuscriptRootPinError_eq (m n : ℕ) :
    manuscriptRootPinError m n = 4 * ((m + 3 : ℕ) : ℝ) * manuscriptRootNu m n := by
  unfold manuscriptRootPinError manuscriptRootNu
  ring

theorem manuscriptRootNu_twice_le_pinError (m n : ℕ) :
    2 * manuscriptRootNu m n ≤ manuscriptRootPinError m n := by
  have hk : (1 : ℝ) ≤ (m + 3 : ℕ) := by exact_mod_cast (show 1 ≤ m + 3 by omega)
  have hm := mul_le_mul_of_nonneg_right hk (manuscriptRootNu_nonneg m n)
  rw [manuscriptRootPinError_eq]
  nlinarith only [hm, manuscriptRootNu_nonneg m n]

theorem manuscriptRoot_heavy_threshold : manuscriptRootTau ≤
    (1 / 64 : ℝ) * ((1 / 12 : ℝ) ^ (3 / 2 : ℝ)) := by
  have hp := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 12)
    (by norm_num : (1 / 12 : ℝ) ≤ 1) (by norm_num : (3 / 2 : ℝ) ≤ 2)
  norm_num [Real.rpow_two, manuscriptRootTau] at hp ⊢
  linarith only [hp]

namespace ManuscriptRootOrderConditions

variable {m n : ℕ} {r : ℝ}

theorem heavy_budget (H : ManuscriptRootOrderConditions m n r) :
    ((m + 1 : ℕ) : ℝ) * manuscriptRootNu m n ≤ (r / 4) ^ (m + 1) / 2 := by
  have hp : 0 < (m + 1 : ℕ) := by omega
  have hpR : (0 : ℝ) < (m + 1 : ℕ) := Nat.cast_pos.mpr hp
  have he := (le_div_iff₀ (show 0 < 2 * ((m + 1 : ℕ) : ℝ) by positivity)).mp H.heavy_error
  nlinarith only [he]

theorem heavy_deletion (H : ManuscriptRootOrderConditions m n r) (hr : 0 < r)
    (hr1 : r ≤ 1) : r / 4 + ((m + 3 : ℕ) : ℝ) / n ≤ r / 2 := by
  have hν := manuscriptRootNu_nonneg m n
  have hp := pow_le_of_le_one (by positivity : 0 ≤ r / 4)
    (by linarith only [hr1] : r / 4 ≤ 1) (Nat.succ_ne_zero m)
  rw [Nat.succ_eq_add_one] at hp
  have hm : (1 : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast (show 1 ≤ m + 1 by omega)
  have hmul := mul_le_mul_of_nonneg_right hm hν
  have he := H.heavy_budget
  have hνbound : manuscriptRootNu m n ≤ r / 8 := by nlinarith only [hp, hmul, he]
  have heq : ((m + 3 : ℕ) : ℝ) / n = manuscriptRootNu m n / 2 := by
    unfold manuscriptRootNu
    ring
  rw [heq]
  linarith only [hνbound, hr]

theorem pin_budgets (H : ManuscriptRootOrderConditions m n r) :
    manuscriptRootNu m n ≤ manuscriptRootTau / 4 ∧
      2 * manuscriptRootNu m n ^ 2 / (manuscriptRootTau / 4) ^ 2 <
        (manuscriptRootTau - manuscriptRootNu m n) ^ (m + 1) -
          ((m + 1 : ℕ) : ℝ) * manuscriptRootNu m n := by
  let ν := manuscriptRootNu m n
  let e := manuscriptRootPinError m n
  let τ := manuscriptRootTau
  let u := manuscriptRootPinMass m
  have hν : 0 ≤ ν := manuscriptRootNu_nonneg m n
  have hτ : 0 < τ := manuscriptRootTau_pos
  have hu : 0 < u := pow_pos (by positivity : 0 < τ / 2) (m + 1)
  have hν2 : 2 * ν ≤ e := manuscriptRootNu_twice_le_pinError m n
  have hνe : ν ≤ e := by linarith only [hν2, hν]
  have heτ : e ≤ τ / 4 := H.pin_error
  have hντ : ν ≤ τ / 4 := hνe.trans heτ
  have hlinear : ((m + 1 : ℕ) : ℝ) * ν ≤ u / 4 := by
    by_cases hm0 : m = 0
    · have hu0 : u = τ / 2 := by simp only [u, manuscriptRootPinMass, hm0, Nat.zero_add, pow_one, τ]
      have hm1 : ((m + 1 : ℕ) : ℝ) = 1 := by simp [hm0]
      rw [hm1, one_mul, hu0]
      linarith only [hν2, heτ]
    · have hm : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
      have hmn := mul_le_mul_of_nonneg_right hm hν
      have hme := mul_le_mul_of_nonneg_left hν2 (Nat.cast_nonneg m)
      have hlin := H.pin_linear
      change (m : ℝ) * e ≤ u / 8 at hlin
      push_cast
      nlinarith only [hmn, hme, hlin, hu]
  have hpow : u ≤ (τ - ν) ^ (m + 1) :=
    pow_le_pow_left₀ (by positivity) (by linarith only [hντ, hτ]) _
  have hsq : ν ^ 2 ≤ e ^ 2 := pow_le_pow_left₀ hν hνe 2
  have hquad : 2 * ν ^ 2 / (τ / 4) ^ 2 < u / 8 := by
    have hh := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq
      (by norm_num : (0 : ℝ) ≤ 32)) (sq_nonneg τ)
    have heq : 2 * ν ^ 2 / (τ / 4) ^ 2 = 32 * ν ^ 2 / τ ^ 2 := by field_simp; ring
    rw [heq]
    exact hh.trans_lt H.pin_square
  exact ⟨hντ, by linarith only [hquad, hpow, hlinear, hu]⟩

theorem injection_error {X : Type*} [Fintype X] [DecidableEq X]
    (H : ManuscriptRootOrderConditions m n r) (hX : Fintype.card X = n)
    (j : ℕ) (hj : j ≤ m + 1) : error (Fin j) X ≤ manuscriptRootNu m n := by
  have hN := H.order
  have hjn : j < Fintype.card X := by rw [hX]; omega
  have hj2 : 2 * j ≤ Fintype.card X := by rw [hX]; omega
  have he := error_le_two_card_div (X := X) (J := Fin j)
    (by simpa only [Fintype.card_fin] using hjn) (by simpa only [Fintype.card_fin] using hj2)
  rw [Fintype.card_fin, hX] at he
  apply he.trans
  unfold manuscriptRootNu
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (show j ≤ m + 3 by omega)) (by norm_num)

end ManuscriptRootOrderConditions
end SingletonTransfer.KGraph
