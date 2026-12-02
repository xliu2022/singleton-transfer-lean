module

public import SingletonTransfer.Palette.ShadowSelectorParameters
public import Mathlib.Data.Nat.Choose.Bounds

/-!
# Explicit rational scalar choices for the shadow selector

The anchor is slightly smaller than the manuscript's fractional-power
anchor. This permits rational scalar arithmetic while retaining the
same sufficient bound `q ≥ 2^100 h^8`.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Palette

def shadowSelectorEta (h : ℕ) : ℝ := 1 / ((2 : ℝ) ^ 20 * h)

def shadowSelectorLength (h : ℕ) : ℕ := 2 ^ 20 * h ^ 2

def shadowSelectorAnchor (h : ℕ) : ℝ := shadowSelectorEta h ^ 2 / (2 : ℝ) ^ 16

theorem shadowSelector_q_bounds {q h : ℕ} (hh : 1 ≤ h) (hq : 2 ^ 100 * h ^ 8 ≤ q) :
    (2 : ℝ) ^ 100 ≤ q ∧ (2 : ℝ) ^ 90 * (h : ℝ) ^ 3 ≤ q ∧
      (2 : ℝ) ^ 90 * h ≤ q ∧ (2 : ℝ) ^ 40 * (h : ℝ) ^ 2 ≤ q := by
  have hhR : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hqR : (2 : ℝ) ^ 100 * (h : ℝ) ^ 8 ≤ q := by exact_mod_cast hq
  have hp38 : (h : ℝ) ^ 3 ≤ (h : ℝ) ^ 8 := pow_le_pow_right₀ hhR (by decide)
  have hp13 : (h : ℝ) ≤ (h : ℝ) ^ 3 := by
    simpa only [pow_one] using pow_le_pow_right₀ hhR (show 1 ≤ 3 by decide)
  have hp23 : (h : ℝ) ^ 2 ≤ (h : ℝ) ^ 3 := pow_le_pow_right₀ hhR (by decide)
  have hq3 : (2 : ℝ) ^ 90 * (h : ℝ) ^ 3 ≤ q := by
    calc
      _ ≤ (2 : ℝ) ^ 100 * (h : ℝ) ^ 3 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ ≤ (2 : ℝ) ^ 100 * (h : ℝ) ^ 8 := mul_le_mul_of_nonneg_left hp38 (by positivity)
      _ ≤ q := hqR
  refine ⟨?_, hq3, ?_, ?_⟩
  · have h8 : (1 : ℝ) ≤ (h : ℝ) ^ 8 := one_le_pow₀ hhR
    have hm := mul_le_mul_of_nonneg_left h8 (by positivity : 0 ≤ (2 : ℝ) ^ 100)
    simpa only [mul_one] using hm.trans hqR
  · exact (mul_le_mul_of_nonneg_left hp13 (by positivity)).trans hq3
  · calc
      _ ≤ (2 : ℝ) ^ 90 * (h : ℝ) ^ 2 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ ≤ (2 : ℝ) ^ 90 * (h : ℝ) ^ 3 := mul_le_mul_of_nonneg_left hp23 (by positivity)
      _ ≤ q := hq3

theorem shadowSelectorEta_pos {h : ℕ} (hh : 1 ≤ h) : 0 < shadowSelectorEta h := by
  have hhR : (0 : ℝ) < h := Nat.cast_pos.mpr (by omega)
  unfold shadowSelectorEta
  positivity

theorem shadowSelectorEta_le {h : ℕ} (hh : 1 ≤ h) :
    shadowSelectorEta h ≤ 1 / (2 : ℝ) ^ 20 := by
  have hhR : (1 : ℝ) ≤ h := by exact_mod_cast hh
  apply one_div_le_one_div_of_le (by positivity)
  exact le_mul_of_one_le_right (by positivity) hhR

theorem shadowSelectorAnchor_pos {h : ℕ} (hh : 1 ≤ h) : 0 < shadowSelectorAnchor h :=
  div_pos (sq_pos_of_pos (shadowSelectorEta_pos hh)) (by positivity)

theorem shadowSelector_anchor_size {q h : ℕ} (hq : 0 < q) (hh : 1 ≤ h)
    {a : ℝ} (ha : shadowSelectorEta h / q < a) :
    shadowSelectorAnchor h ≤ (1 / 4 : ℝ) *
      (a / shadowSelectorNorm q) ^ (3 / 2 : ℝ) := by
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hη := shadowSelectorEta_pos hh
  have hηone : shadowSelectorEta h ≤ 1 := (shadowSelectorEta_le hh).trans (by norm_num)
  have hr : 0 < shadowSelectorNorm q := by unfold shadowSelectorNorm; positivity
  have hratio : shadowSelectorEta h / 64 ≤ a / shadowSelectorNorm q := by
    apply (le_div_iff₀ hr).mpr
    unfold shadowSelectorNorm
    have he : shadowSelectorEta h / 64 * (64 / (q : ℝ)) = shadowSelectorEta h / q := by ring
    rw [he]
    exact ha.le
  have hexp : (shadowSelectorEta h / 64) ^ 2 ≤
      (shadowSelectorEta h / 64) ^ (3 / 2 : ℝ) := by
    simpa only [Real.rpow_two] using Real.rpow_le_rpow_of_exponent_ge
      (div_pos hη (by norm_num : (0 : ℝ) < 64))
      (by linarith only [hηone] : shadowSelectorEta h / 64 ≤ 1)
      (by norm_num : (3 / 2 : ℝ) ≤ 2)
  calc
    _ ≤ (1 / 4 : ℝ) * (shadowSelectorEta h / 64) ^ 2 := by
      unfold shadowSelectorAnchor
      nlinarith only [sq_nonneg (shadowSelectorEta h)]
    _ ≤ (1 / 4 : ℝ) * (shadowSelectorEta h / 64) ^ (3 / 2 : ℝ) := by gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) hratio (by norm_num)) (by norm_num)

theorem shadowSelector_high_anchor_bound {q h : ℕ} (hh : 1 ≤ h)
    (hq : 2 ^ 100 * h ^ 8 ≤ q) :
    shadowSelectorNorm q ^ 2 / shadowSelectorAnchor h ≤ shadowSelectorEta h / (4 * q) := by
  obtain ⟨hqbig, hq3, _, _⟩ := shadowSelector_q_bounds hh hq
  have hqR : (0 : ℝ) < q := lt_of_lt_of_le (by positivity) hqbig
  have hhR : (0 : ℝ) < h := Nat.cast_pos.mpr (by omega)
  have he : shadowSelectorNorm q ^ 2 / shadowSelectorAnchor h =
      (2 : ℝ) ^ 68 * (h : ℝ) ^ 2 / (q : ℝ) ^ 2 := by
    unfold shadowSelectorNorm shadowSelectorAnchor shadowSelectorEta
    field_simp
    ring
  have he' : shadowSelectorEta h / (4 * q) = 1 / ((2 : ℝ) ^ 22 * h * q) := by
    unfold shadowSelectorEta
    ring
  rw [he, he']
  apply (div_le_div_iff₀ (sq_pos_of_pos hqR) (by positivity)).mpr
  convert mul_le_mul_of_nonneg_right hq3 hqR.le using 1 <;> ring

theorem shadowSelector_second_leak_bound {q h : ℕ} (hh : 1 ≤ h)
    (hq : 2 ^ 100 * h ^ 8 ≤ q) :
    (96 : ℝ) / q ≤ shadowSelectorEta h / 4 := by
  obtain ⟨hqbig, _, hq1, _⟩ := shadowSelector_q_bounds hh hq
  have hqR : (0 : ℝ) < q := lt_of_lt_of_le (by positivity) hqbig
  have hhR : (0 : ℝ) < h := Nat.cast_pos.mpr (by omega)
  have he : shadowSelectorEta h / 4 = 1 / ((2 : ℝ) ^ 22 * h) := by
    unfold shadowSelectorEta
    ring
  rw [he]
  apply (div_le_div_iff₀ hqR (by positivity)).mpr
  have hc : (96 : ℝ) * (2 : ℝ) ^ 22 ≤ (2 : ℝ) ^ 90 := by norm_num
  have hm := mul_le_mul_of_nonneg_right hc hhR.le
  nlinarith only [hm, hq1]

theorem shadowSelector_star_small {q h : ℕ} (hh : 1 ≤ h)
    (hq : 2 ^ 100 * h ^ 8 ≤ q) :
    (h : ℝ) * shadowSelectorStarBound q (shadowSelectorEta h) < 1 := by
  obtain ⟨hqbig, _, _, hq2⟩ := shadowSelector_q_bounds hh hq
  have hqR : (0 : ℝ) < q := lt_of_lt_of_le (by positivity) hqbig
  have hhR : (0 : ℝ) < h := Nat.cast_pos.mpr (by omega)
  have he : (h : ℝ) * shadowSelectorStarBound q (shadowSelectorEta h) =
      768 / (2 : ℝ) ^ 20 + (24768 * (2 : ℝ) ^ 20) * ((h : ℝ) ^ 2 / q) := by
    unfold shadowSelectorStarBound shadowSelectorNorm shadowSelectorMissing shadowSelectorEta
    field_simp
    ring
  have hratio : (h : ℝ) ^ 2 / q ≤ 1 / (2 : ℝ) ^ 40 := by
    apply (div_le_div_iff₀ hqR (by positivity)).mpr
    simpa only [one_mul, mul_one, mul_comm] using hq2
  rw [he]
  calc
    _ ≤ 768 / (2 : ℝ) ^ 20 + (24768 * (2 : ℝ) ^ 20) * (1 / (2 : ℝ) ^ 40) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hratio (by positivity))
    _ < 1 := by norm_num

end SingletonTransfer.Palette
