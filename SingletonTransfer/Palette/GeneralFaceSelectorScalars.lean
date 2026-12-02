module

public import SingletonTransfer.Palette.HigherFaceSelectorScalars

/-!
# The manuscript threshold for the general face selector

The general selector needs no three-uniform clique budget.  Its actual
parameters follow from the stated bound `8 * T * choose T k`, with
`T = 2^20 * h^2`.  This keeps the scalar conditions used by the selector
separate from the additional conditions of the directed three-graph branch.
-/

@[expose] public section

namespace SingletonTransfer.Palette

def generalFaceSelectorBound (k h : ℕ) : ℕ :=
  8 * shadowSelectorLength h * (shadowSelectorLength h).choose k

structure GeneralFaceSelectorScalars (q h : ℕ) : Prop where
  deficit_pos : 0 < directedGuardDeficit q
  deficit_small : directedGuardDeficit q < 1 / 8388608
  deficit_sixteenth : directedGuardDeficit q ≤ 1 / 16
  error_pos : 0 < directedClosureError q
  root_capacity : (q : ℝ) * directedGuardDeficit q < 1
  total_capacity : (q : ℝ) * (directedGuardDeficit q + directedClosureError q) < 1
  coverage : 2 * shadowSelectorEta h + (q : ℝ) * directedClosureError q < 1 / 4
  section_error : 4 * directedClosureError q < 3 * directedGuardDeficit q / 50
  data_lift : (h : ℝ) * (8 * (104 * shadowSelectorEta h +
    2 * (q : ℝ) * directedClosureError q) + 136 * directedGuardDeficit q) < 1 / 2
  length_three : 3 ≤ shadowSelectorLength h
  length_twice : 2 * h ≤ shadowSelectorLength h
  data_mass : ((h : ℝ) - 1) / shadowSelectorLength h ≤ shadowSelectorEta h

private theorem self_le_choose_of_le_half {n k : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n / 2) : n ≤ n.choose k := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
      exact (ih (by omega)).trans
        (Nat.choose_le_succ_of_lt_half_left (by omega))

theorem generalFaceSelector_q_bounds {q k h : ℕ}
    (hk : 3 ≤ k) (hkh : k ≤ h) (hq : generalFaceSelectorBound k h ≤ q) :
    (2 : ℝ) ^ 40 ≤ q ∧ 20000 * (2 : ℝ) ^ 20 * h ≤ q := by
  have hh : 1 ≤ h := by omega
  have hh2 : h ≤ h ^ 2 := by
    simpa only [pow_one] using pow_le_pow_right₀ hh (show 1 ≤ 2 by decide)
  have hTbase : 2 ^ 20 ≤ shadowSelectorLength h := by
    simpa only [shadowSelectorLength, mul_one] using
      Nat.mul_le_mul_left (2 ^ 20) (one_le_pow₀ hh : 1 ≤ h ^ 2)
  have hTlinear : 2 ^ 20 * h ≤ shadowSelectorLength h :=
    Nat.mul_le_mul_left (2 ^ 20) hh2
  have hTh : 2 * h ≤ shadowSelectorLength h := by
    exact (Nat.mul_le_mul_left 2 hh2).trans
      (Nat.mul_le_mul_right (h ^ 2) (by norm_num : 2 ≤ 2 ^ 20))
  have hTchoose : shadowSelectorLength h ≤ (shadowSelectorLength h).choose k :=
    self_le_choose_of_le_half (by omega) (by omega)
  have hqSquare : 8 * shadowSelectorLength h * shadowSelectorLength h ≤ q :=
    (Nat.mul_le_mul_left (8 * shadowSelectorLength h) hTchoose).trans hq
  have hqBig : 2 ^ 40 ≤ q := by
    calc
      2 ^ 40 ≤ 8 * (2 ^ 20) * (2 ^ 20) := by norm_num
      _ ≤ 8 * shadowSelectorLength h * shadowSelectorLength h :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 8 hTbase) hTbase
      _ ≤ q := hqSquare
  have hqLinear : 20000 * 2 ^ 20 * h ≤ q := by
    calc
      20000 * 2 ^ 20 * h ≤ 8 * (2 ^ 20) * (2 ^ 20 * h) := by
        norm_num
        omega
      _ ≤ 8 * shadowSelectorLength h * shadowSelectorLength h :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 8 hTbase) hTlinear
      _ ≤ q := hqSquare
  exact ⟨by exact_mod_cast hqBig, by exact_mod_cast hqLinear⟩

theorem general_face_selector_scalars {k h q : ℕ}
    (hk : 3 ≤ k) (hkh : k ≤ h) (hq : generalFaceSelectorBound k h ≤ q) :
    GeneralFaceSelectorScalars q h ∧
    directedGuardDeficit q < KGraph.productClosureRadius (1 / 2) ∧
    k ≤ shadowSelectorLength h ∧
    (shadowSelectorLength h : ℝ) * ((shadowSelectorLength h).choose k : ℝ) *
      (2 * directedGuardDeficit q) < 1 ∧ 1 ≤ q.choose 2 := by
  have hh : 1 ≤ h := by omega
  obtain ⟨hqbig, hqlinear⟩ := generalFaceSelector_q_bounds hk hkh hq
  have hqpos : (0 : ℝ) < q :=
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2 ^ 40) hqbig
  have hhpos : (0 : ℝ) < h := Nat.cast_pos.mpr (by omega)
  let r := directedGuardDeficit q
  let ξ := directedClosureError q
  let η := shadowSelectorEta h
  have hr : 0 < r := by dsimp only [r, directedGuardDeficit]; positivity
  have hξ : 0 < ξ := by change 0 < r ^ 2 / 100; positivity
  have hη : 0 < η := shadowSelectorEta_pos hh
  have hre : (q : ℝ) * r = 1 - r / 2 := by
    dsimp only [r, directedGuardDeficit]
    field_simp
    ring
  have hqr : (q : ℝ) * r < 1 := by linarith only [hre, hr]
  have hrq : r ≤ 1 / (q : ℝ) :=
    (le_div_iff₀ hqpos).mpr (by linarith only [hqr])
  have hrsmall : r < 1 / 8388608 := by
    have hh' := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2 ^ 40) hqbig
    exact (hrq.trans hh').trans_lt (by norm_num)
  have hr16 : r ≤ 1 / 16 := by linarith only [hrsmall]
  have hrη : r ≤ η / 20000 := by
    have hh' := one_div_le_one_div_of_le
      (by positivity : (0 : ℝ) < 20000 * (2 : ℝ) ^ 20 * h) hqlinear
    have he : 1 / (20000 * (2 : ℝ) ^ 20 * h) = η / 20000 := by
      dsimp only [η, shadowSelectorEta]
      ring
    exact (hrq.trans hh').trans_eq he
  have hqξ : (q : ℝ) * ξ ≤ r / 100 := by
    have hm := mul_le_mul_of_nonneg_right hqr.le hr.le
    change (q : ℝ) * (r ^ 2 / 100) ≤ r / 100
    nlinarith only [hm]
  have hcap : (q : ℝ) * (r + ξ) < 1 := by
    rw [mul_add, hre]
    linarith only [hqξ, hr]
  have hηsmall : η ≤ 1 / (2 : ℝ) ^ 20 := shadowSelectorEta_le hh
  have hcover : 2 * η + (q : ℝ) * ξ < 1 / 4 := by
    norm_num at hηsmall
    linarith only [hηsmall, hqξ, hrsmall]
  have hsec : 4 * ξ < 3 * r / 50 := by
    have hm := mul_le_mul_of_nonneg_right hr16 hr.le
    change 4 * (r ^ 2 / 100) < 3 * r / 50
    nlinarith only [hm, hr]
  have hdata : (h : ℝ) * (8 * (104 * η + 2 * (q : ℝ) * ξ) + 136 * r) < 1 / 2 := by
    have hsmall : 8 * (104 * η + 2 * (q : ℝ) * ξ) + 136 * r ≤ 833 * η := by
      linarith only [hqξ, hrη, hη]
    have he : (h : ℝ) * η = 1 / (2 : ℝ) ^ 20 := by
      dsimp only [η, shadowSelectorEta]
      field_simp
    have hm := mul_le_mul_of_nonneg_left hsmall hhpos.le
    nlinarith only [hm, he]
  have hT2 : 2 * h ≤ shadowSelectorLength h := by
    have hpow : h ≤ h ^ 2 := by
      simpa only [pow_one] using pow_le_pow_right₀ hh (show 1 ≤ 2 by decide)
    exact (Nat.mul_le_mul_left 2 hpow).trans
      (Nat.mul_le_mul_right (h ^ 2) (by norm_num : 2 ≤ 2 ^ 20))
  have hT3 : 3 ≤ shadowSelectorLength h := by omega
  have hTpos : (0 : ℝ) < shadowSelectorLength h := Nat.cast_pos.mpr (by omega)
  have hmass : ((h : ℝ) - 1) / shadowSelectorLength h ≤ η := by
    have he : (h : ℝ) / shadowSelectorLength h = η := by
      simp only [shadowSelectorLength, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      dsimp only [η, shadowSelectorEta]
      field_simp
    exact (div_le_div_of_nonneg_right (sub_le_self (h : ℝ) (by norm_num)) hTpos.le).trans_eq he
  have hS : GeneralFaceSelectorScalars q h :=
    ⟨hr, hrsmall, hr16, hξ, hqr, hcap, hcover, hsec, hdata, hT3, hT2, hmass⟩
  have hC : 0 ≤ (shadowSelectorLength h : ℝ) * ((shadowSelectorLength h).choose k : ℝ) :=
    by positivity
  have hbound : 8 * (shadowSelectorLength h : ℝ) *
      ((shadowSelectorLength h).choose k : ℝ) ≤ q := by exact_mod_cast hq
  have hclique : (shadowSelectorLength h : ℝ) * ((shadowSelectorLength h).choose k : ℝ) *
      (2 * r) ≤ 1 / 4 := by
    have hm := mul_le_mul_of_nonneg_left hrq
      (show 0 ≤ 2 * ((shadowSelectorLength h : ℝ) * ((shadowSelectorLength h).choose k : ℝ))
        by positivity)
    have hd : 2 * ((shadowSelectorLength h : ℝ) * ((shadowSelectorLength h).choose k : ℝ)) /
        (q : ℝ) ≤ 1 / 4 := (div_le_iff₀ hqpos).mpr (by linarith only [hbound])
    calc
      _ = 2 * ((shadowSelectorLength h : ℝ) * ((shadowSelectorLength h).choose k : ℝ)) * r := by ring
      _ ≤ 2 * ((shadowSelectorLength h : ℝ) * ((shadowSelectorLength h).choose k : ℝ)) *
          (1 / (q : ℝ)) := hm
      _ = 2 * ((shadowSelectorLength h : ℝ) * ((shadowSelectorLength h).choose k : ℝ)) /
          (q : ℝ) := by ring
      _ ≤ 1 / 4 := hd
  have hq2 : 2 ≤ q := by
    exact_mod_cast (show (2 : ℝ) ≤ q from (by norm_num : (2 : ℝ) ≤ 2 ^ 40).trans hqbig)
  exact ⟨hS, hrsmall.trans productClosureRadius_half_lower, by omega,
    hclique.trans_lt (by norm_num), Nat.succ_le_iff.mpr (Nat.choose_pos hq2)⟩

end SingletonTransfer.Palette
