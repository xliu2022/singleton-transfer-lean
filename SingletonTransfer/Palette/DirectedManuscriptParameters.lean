module

public import SingletonTransfer.Palette.ShadowSelectorScalars
public import SingletonTransfer.Palette.DirectedProductClosure
public import Mathlib.Algebra.Order.Floor.Semiring

/-! # The literal finite parameters in the directed product lemma

The order conditions below are exactly the nine displayed inequalities of
the manuscript, with `ε = 1/(n-1)` and `ξ = 8 ε²/τ`.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Palette

open InjectionChannel

def directedManuscriptEta (h : ℕ) : ℝ := shadowSelectorEta h
def directedManuscriptTau (h : ℕ) : ℝ := directedManuscriptEta h ^ 2 / 2 ^ 20
def directedManuscriptLength (h : ℕ) : ℕ := shadowSelectorLength h + 1
def directedManuscriptRadius (h : ℕ) : ℝ :=
  min (directedManuscriptEta h / 20000)
    (min (directedManuscriptTau h / 64)
      (min (1 / 16) (1 / (24 * (directedManuscriptLength h : ℝ) *
        ((directedManuscriptLength h).choose 3 : ℝ)))))
def directedManuscriptEpsilon (n : ℕ) : ℝ := 1 / ((n : ℝ) - 1)
def directedManuscriptXi (h n : ℕ) : ℝ :=
  8 * directedManuscriptEpsilon n ^ 2 / directedManuscriptTau h

structure DirectedManuscriptOrderConditions (h n : ℕ) (r : ℝ) : Prop where
  deletion : 2 / (n : ℝ) ≤ directedManuscriptEta h * r / 2
  heavy_error : directedManuscriptEpsilon n ≤ directedManuscriptEta h * r / 32
  pin_error : directedManuscriptEpsilon n ≤ directedManuscriptTau h / 4
  pin_exception : 2 / (n : ℝ) +
    32 * directedManuscriptEpsilon n ^ 2 / directedManuscriptTau h ^ 2 <
      directedManuscriptTau h / 2
  closure_eta : directedManuscriptXi h n ≤ directedManuscriptEta h * r / 100
  closure_square : directedManuscriptXi h n ≤ r ^ 2 / 100
  cross_error : directedManuscriptEpsilon n ≤ 16 * r ^ 2
  guard_nonempty : 2 / r ≤ (n : ℝ)
  clique : 6 * (directedManuscriptLength h : ℝ) *
    ((directedManuscriptLength h).choose 3 : ℝ) * (r + 1 / (n : ℝ)) < 1

theorem directedManuscriptEta_pos {h : ℕ} (hh : 1 ≤ h) : 0 < directedManuscriptEta h :=
  shadowSelectorEta_pos hh

theorem directedManuscriptEta_le {h : ℕ} (hh : 1 ≤ h) :
    directedManuscriptEta h ≤ 1 / 2 ^ 20 := shadowSelectorEta_le hh

theorem directedManuscriptTau_pos {h : ℕ} (hh : 1 ≤ h) : 0 < directedManuscriptTau h := by
  unfold directedManuscriptTau
  exact div_pos (sq_pos_of_pos (directedManuscriptEta_pos hh)) (by norm_num)

theorem directedManuscriptLength_ge {h : ℕ} (hh : 1 ≤ h) :
    2 * h ≤ directedManuscriptLength h := by
  have hh2 : h ≤ h ^ 2 := by simpa using pow_le_pow_right₀ hh (show 1 ≤ 2 by decide)
  have hmul := (Nat.mul_le_mul_left 2 hh2).trans
    (Nat.mul_le_mul_right (h ^ 2) (by norm_num : 2 ≤ 2 ^ 20))
  exact hmul.trans (Nat.le_succ _)

theorem directedManuscriptLength_eq_ceil {h : ℕ} (_hh : 1 ≤ h) :
    directedManuscriptLength h = ⌈(h : ℝ) / directedManuscriptEta h⌉₊ + 1 := by
  have he : (h : ℝ) / directedManuscriptEta h = (shadowSelectorLength h : ℝ) := by
    change (h : ℝ) / (1 / ((2 : ℝ) ^ 20 * h)) = ((2 ^ 20 * h ^ 2 : ℕ) : ℝ)
    rw [div_eq_mul_inv, one_div, inv_inv]
    push_cast
    ring
  simp only [he, Nat.ceil_natCast, directedManuscriptLength]

theorem directedManuscriptLength_mul_eta {h : ℕ} (hh : 1 ≤ h) :
    (directedManuscriptLength h : ℝ) * directedManuscriptEta h =
      (h : ℝ) + directedManuscriptEta h := by
  have hh0 : (h : ℝ) ≠ 0 := (Nat.cast_pos.mpr (show 0 < h by omega)).ne'
  simp only [directedManuscriptLength, shadowSelectorLength, directedManuscriptEta,
    shadowSelectorEta, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  field_simp

theorem directedManuscriptRadius_bounds {h : ℕ} {r : ℝ}
    (hr : r < directedManuscriptRadius h) :
    r < directedManuscriptEta h / 20000 ∧ r < directedManuscriptTau h / 64 ∧
      r < 1 / 16 ∧
      r < 1 / (24 * (directedManuscriptLength h : ℝ) *
        ((directedManuscriptLength h).choose 3 : ℝ)) := by
  simpa only [directedManuscriptRadius, lt_min_iff] using hr

theorem directedManuscriptRadius_pos {h : ℕ} (hh : 3 ≤ h) :
    0 < directedManuscriptRadius h := by
  have hη := directedManuscriptEta_pos (show 1 ≤ h by omega)
  have hτ := directedManuscriptTau_pos (show 1 ≤ h by omega)
  have hT : 3 ≤ directedManuscriptLength h :=
    (show 3 ≤ 2 * h by omega).trans (directedManuscriptLength_ge (by omega))
  have hT0 : (0 : ℝ) < directedManuscriptLength h := Nat.cast_pos.mpr (by omega)
  have hchoose : (0 : ℝ) < (directedManuscriptLength h).choose 3 :=
    Nat.cast_pos.mpr (Nat.choose_pos hT)
  unfold directedManuscriptRadius
  exact lt_min (by positivity) (lt_min (by positivity) (lt_min (by norm_num) (by positivity)))

theorem directedManuscript_heavy_threshold {h : ℕ} (hh : 1 ≤ h) :
    2 * directedManuscriptTau h ≤
      (1 / 64 : ℝ) * (directedManuscriptEta h / 6) ^ (3 / 2 : ℝ) := by
  have hη := directedManuscriptEta_pos hh
  have hη1 : directedManuscriptEta h ≤ 1 := (directedManuscriptEta_le hh).trans (by norm_num)
  have hp := Real.rpow_le_rpow_of_exponent_ge
    (by positivity : 0 < directedManuscriptEta h / 6)
    (by linarith only [hη1] : directedManuscriptEta h / 6 ≤ 1)
    (by norm_num : (3 / 2 : ℝ) ≤ 2)
  rw [Real.rpow_two] at hp
  unfold directedManuscriptTau
  norm_num only [Nat.reducePow]
  nlinarith only [hp, sq_nonneg (directedManuscriptEta h)]

namespace DirectedManuscriptOrderConditions

variable {h n : ℕ} {r : ℝ}

theorem order_large (H : DirectedManuscriptOrderConditions h n r) (hr : 0 < r)
    (hrr : r < directedManuscriptRadius h) : 12 ≤ n := by
  have hr16 := (directedManuscriptRadius_bounds hrr).2.2.1
  have hnR : 32 < (n : ℝ) := by
    have hh : (32 : ℝ) < 2 / r := (lt_div_iff₀ hr).mpr (by linarith only [hr16])
    exact hh.trans_le H.guard_nonempty
  have hnN : 32 < n := by exact_mod_cast hnR
  omega

theorem epsilon_pos (H : DirectedManuscriptOrderConditions h n r) (hr : 0 < r)
    (hrr : r < directedManuscriptRadius h) : 0 < directedManuscriptEpsilon n := by
  have hn := H.order_large hr hrr
  have hnR : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  exact div_pos (by norm_num) (sub_pos.mpr hnR)

theorem inverse_le_epsilon (H : DirectedManuscriptOrderConditions h n r) (hr : 0 < r)
    (hrr : r < directedManuscriptRadius h) : 1 / (n : ℝ) ≤ directedManuscriptEpsilon n := by
  have hn := H.order_large hr hrr
  have hnR : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  exact one_div_le_one_div_of_le (by linarith only [hnR]) (by linarith)

theorem epsilon_sq_le (H : DirectedManuscriptOrderConditions h n r) (hh : 1 ≤ h) :
    directedManuscriptEpsilon n ^ 2 ≤ r ^ 2 * directedManuscriptTau h / 800 := by
  have hτ := directedManuscriptTau_pos hh
  have he := (div_le_iff₀ hτ).mp H.closure_square
  nlinarith only [he]

theorem pin_budgets (H : DirectedManuscriptOrderConditions h n r) (hh : 1 ≤ h)
    (hr : 0 < r) (hrr : r < directedManuscriptRadius h) :
    6 / (n : ℝ) ≤ directedManuscriptTau h / 4 ∧
      2 * (6 / (n : ℝ)) ^ 2 / (directedManuscriptTau h / 4) ^ 2 <
        directedManuscriptTau h - 6 / (n : ℝ) - 6 / (n : ℝ) := by
  let τ := directedManuscriptTau h
  let ε := directedManuscriptEpsilon n
  let δ : ℝ := 6 / (n : ℝ)
  have hτ : 0 < τ := directedManuscriptTau_pos hh
  have hε : 0 ≤ ε := (H.epsilon_pos hr hrr).le
  have hδ : 0 ≤ δ := by dsimp only [δ]; positivity
  have hrτ : r < τ / 64 := (directedManuscriptRadius_bounds hrr).2.1
  have hη1 : directedManuscriptEta h ≤ 1 := (directedManuscriptEta_le hh).trans (by norm_num)
  have hδeps : δ ≤ 6 * ε := by
    have hh' := mul_le_mul_of_nonneg_left (H.inverse_le_epsilon hr hrr) (by norm_num : (0 : ℝ) ≤ 6)
    simpa only [δ, ε, one_div, div_eq_mul_inv, one_mul] using hh'
  have hεr : ε ≤ r / 32 :=
    H.heavy_error.trans (by nlinarith only [mul_le_mul_of_nonneg_right hη1 hr.le])
  have hδτ : δ ≤ τ / 32 := by linarith only [hδeps, hεr, hrτ, hτ]
  have hepssq : ε ^ 2 ≤ r ^ 2 * τ / 800 := H.epsilon_sq_le hh
  have hδsq : δ ^ 2 ≤ 36 * ε ^ 2 := by nlinarith only [hδeps, hδ, hε, sq_nonneg (δ - 6 * ε)]
  have hrsq : r ^ 2 ≤ τ ^ 2 / 4096 := by nlinarith only [hrτ, hr, hτ, sq_nonneg (τ / 64 - r)]
  have hmul := mul_le_mul_of_nonneg_right hrsq hτ.le
  have hbound : δ ^ 2 < τ ^ 3 / 128 := by
    have hτ3 : 0 < τ ^ 3 := pow_pos hτ 3
    nlinarith only [hδsq, hepssq, hmul, hτ3]
  have hleft : 2 * δ ^ 2 / (τ / 4) ^ 2 < τ / 4 := by
    apply (div_lt_iff₀ (sq_pos_of_pos (show 0 < τ / 4 by positivity))).mpr
    nlinarith only [hbound]
  exact ⟨by linarith only [hδτ, hτ], by linarith only [hleft, hδτ, hτ]⟩

theorem closure_delete (H : DirectedManuscriptOrderConditions h n r) (hh : 1 ≤ h)
    (hr : 0 < r) (hrr : r < directedManuscriptRadius h) :
    directedManuscriptEta h * r / 2 + 3 / (n : ℝ) ≤ directedManuscriptEta h * r := by
  have he := H.heavy_error
  have hi := H.inverse_le_epsilon hr hrr
  have hηr : 0 < directedManuscriptEta h * r := mul_pos (directedManuscriptEta_pos hh) hr
  rw [show (3 : ℝ) / (n : ℝ) = 3 * (1 / (n : ℝ)) by ring]
  linarith only [he, hi, hηr]

theorem q_xi_le {q : ℕ} (H : DirectedManuscriptOrderConditions h n r)
    (hh : 1 ≤ h) (hqr : (q : ℝ) * r < 1) :
    (q : ℝ) * directedManuscriptXi h n ≤ directedManuscriptEta h / 100 := by
  have hh' := mul_le_mul_of_nonneg_left H.closure_eta (Nat.cast_nonneg q)
  have hm := mul_le_mul_of_nonneg_left hqr.le (directedManuscriptEta_pos hh).le
  nlinarith only [hh', hm]

end DirectedManuscriptOrderConditions

end SingletonTransfer.Palette
