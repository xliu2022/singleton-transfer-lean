module

public import SingletonTransfer.Palette.ShadowSelectorScalars

/-!
# The manuscript bound supplies every weighted-selector parameter

The tuple length and all scalar choices are explicit. In particular the
record has no unproved numerical premise once `q ≥ 2^100 h^8` and `h ≥ 1`.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Palette

def explicitShadowSelectorParameters {q h : ℕ} (hh : 1 ≤ h)
    (hq : 2 ^ 100 * h ^ 8 ≤ q) : ShadowSelectorParameters q h := by
  obtain ⟨hqbig, _, hqlinear, _⟩ := shadowSelector_q_bounds hh hq
  have hqR : (0 : ℝ) < q := lt_of_lt_of_le (by positivity) hqbig
  have hq0 : 0 < q := Nat.cast_pos.mp hqR
  have hhR : (0 : ℝ) < h := Nat.cast_pos.mpr (by omega)
  have hqmain : (2 : ℝ) ^ 100 * (h : ℝ) ^ 8 ≤ q := by exact_mod_cast hq
  have hη := shadowSelectorEta_pos hh
  have hanchor := shadowSelectorAnchor_pos hh
  have hhigh := shadowSelector_high_anchor_bound hh hq
  have hleak := shadowSelector_second_leak_bound hh hq
  have hN : (shadowSelectorLength h : ℝ) = (2 : ℝ) ^ 20 * (h : ℝ) ^ 2 := by
    simp only [shadowSelectorLength, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hN0 : (0 : ℝ) < shadowSelectorLength h := by rw [hN]; positivity
  have hNat1 : 1 ≤ h ^ 2 := one_le_pow₀ hh
  have hNat2 : h ≤ h ^ 2 := by
    simpa only [pow_one] using pow_le_pow_right₀ hh (show 1 ≤ 2 by decide)
  refine {
    length := shadowSelectorLength h
    eta := shadowSelectorEta h
    anchor := shadowSelectorAnchor h
    q_large := by exact_mod_cast (show (2 : ℝ) ≤ q from (by norm_num : (2 : ℝ) ≤ 2 ^ 100).trans hqbig)
    length_three := ?_
    length_large := ?_
    eta_pos := hη
    anchor_pos := hanchor
    kernel_small := ?_
    clique_small := ?_
    data_small := ?_
    shadow_small := ?_
    shadow_square := ?_
    heavy_cut := ?_
    anchor_size := fun a ha => shadowSelector_anchor_size hq0 hh ha
    leak_small := ?_
    coverage_small := ?_
    high_cut := ?_
    star_small := shadowSelector_star_small hh hq }
  · exact (by norm_num : 3 ≤ 2 ^ 20).trans (by
      simpa only [mul_one, shadowSelectorLength] using Nat.mul_le_mul_left (2 ^ 20) hNat1)
  · exact hNat2.trans (by
      simpa only [one_mul, shadowSelectorLength] using Nat.mul_le_mul_right (h ^ 2) (show 1 ≤ 2 ^ 20 by norm_num))
  · have h54 : (54 : ℝ) ≤ q := (by norm_num : (54 : ℝ) ≤ 2 ^ 100).trans hqbig
    rw [show (6 : ℝ) * (3 / q) = 18 / q by ring]
    apply (div_le_div_iff₀ hqR (by norm_num : (0 : ℝ) < 3)).mpr
    simpa only [one_mul, show (18 : ℝ) * 3 = 54 by norm_num] using h54
  · have hchoose : ((shadowSelectorLength h).choose 3 : ℝ) ≤
        (shadowSelectorLength h : ℝ) ^ 3 := by
      exact_mod_cast Nat.choose_le_pow (shadowSelectorLength h) 3
    have hnum : 18 * (shadowSelectorLength h : ℝ) ^ 4 < q := by
      calc
        _ = (18 * (2 : ℝ) ^ 80) * (h : ℝ) ^ 8 := by rw [hN]; ring
        _ < (2 : ℝ) ^ 100 * (h : ℝ) ^ 8 :=
          mul_lt_mul_of_pos_right (by norm_num) (pow_pos hhR 8)
        _ ≤ q := hqmain
    have hmul : (6 : ℝ) * shadowSelectorLength h * ((shadowSelectorLength h).choose 3) * 3 ≤
        18 * (shadowSelectorLength h : ℝ) ^ 4 := by
      have hm := mul_le_mul_of_nonneg_left hchoose
        (by positivity : 0 ≤ 18 * (shadowSelectorLength h : ℝ))
      nlinarith only [hm]
    calc
      _ = ((6 : ℝ) * shadowSelectorLength h * ((shadowSelectorLength h).choose 3) * 3) / q := by ring
      _ ≤ (18 * (shadowSelectorLength h : ℝ) ^ 4) / q :=
        div_le_div_of_nonneg_right hmul hqR.le
      _ < 1 := (div_lt_one hqR).mpr hnum
  · have he : (h : ℝ) / shadowSelectorLength h = shadowSelectorEta h := by
      rw [hN]
      unfold shadowSelectorEta
      field_simp
    exact (div_le_div_of_nonneg_right (sub_le_self (h : ℝ) (by norm_num : (0 : ℝ) ≤ 1)) hN0.le).trans_eq he
  · unfold shadowSelectorMissing
    apply (div_le_one (by positivity : (0 : ℝ) < 2 * q)).mpr
    have h2 : (2 : ℝ) ≤ q := (by norm_num : (2 : ℝ) ≤ 2 ^ 100).trans hqbig
    linarith only [h2]
  · have he : shadowSelectorThreshold q - (1 - shadowSelectorMissing q) ^ 2 =
        3 / (4 * (q : ℝ) ^ 2) := by
      unfold shadowSelectorThreshold shadowSelectorMissing
      field_simp
      ring
    apply sub_nonneg.mp
    rw [he]
    positivity
  · have hneed : (98304 * (2 : ℝ) ^ 20) * h ≤ q := by
      exact (mul_le_mul_of_nonneg_right (by norm_num :
        98304 * (2 : ℝ) ^ 20 ≤ (2 : ℝ) ^ 90) hhR.le).trans hqlinear
    have hh' : (98304 : ℝ) / (q : ℝ) ^ 2 ≤ 1 / ((2 : ℝ) ^ 20 * h * q) := by
      apply (div_le_div_iff₀ (sq_pos_of_pos hqR) (by positivity)).mpr
      convert mul_le_mul_of_nonneg_right hneed hqR.le using 1 <;> ring
    convert hh' using 1 <;> dsimp only [shadowSelectorNorm, shadowSelectorEta] <;> ring
  · have hpart : (q : ℝ) * (shadowSelectorNorm q ^ 2 / shadowSelectorAnchor h) ≤
        shadowSelectorEta h / 4 := by
      have hm := mul_le_mul_of_nonneg_left hhigh hqR.le
      have he : (q : ℝ) * (shadowSelectorEta h / (4 * q)) = shadowSelectorEta h / 4 := by
        field_simp
      rwa [he] at hm
    have he : (q : ℝ) * (shadowSelectorMissing q * shadowSelectorNorm q) = 96 / q := by
      unfold shadowSelectorMissing shadowSelectorNorm
      field_simp
      ring
    rw [mul_add, he]
    have hm := add_le_add hpart hleak
    linarith only [hm, hη]
  · have he := shadowSelectorEta_le hh
    calc
      _ ≤ 3 * (1 / (2 : ℝ) ^ 20) := mul_le_mul_of_nonneg_left he (by norm_num)
      _ < (2 : ℝ) ^ (-18 : ℝ) := by norm_num
  · have he : shadowSelectorEta h / q - shadowSelectorEta h / (4 * q) -
        shadowSelectorMissing q * (shadowSelectorEta h / 6) = shadowSelectorEta h / (2 * q) := by
      unfold shadowSelectorMissing
      ring
    linarith only [hhigh, he]

end SingletonTransfer.Palette
