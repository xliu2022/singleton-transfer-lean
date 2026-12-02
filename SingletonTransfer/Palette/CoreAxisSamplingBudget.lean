module

public import SingletonTransfer.Weighted.ClosureSamplingBudget

/-! # Uniform finite sampling orders for both core-axis extension budgets -/

@[expose] public section

namespace SingletonTransfer.CoreAxis

theorem exists_sampling_tolerance (m : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ e : ℝ, 0 < e ∧ ∀ ε : ℝ, 0 ≤ ε → ε ≤ e →
      (m : ℝ) * ε + 4 * ε ^ 2 / (128 * r ^ 2) + 4 * ε ^ 2 / (3 / 4) <
        (128 * r ^ 2) ^ m ∧
      (m : ℝ) * ε + 4 * ε ^ 2 / (8 * r) + 4 * ε ^ 2 / (8 * r) < (8 * r) ^ m := by
  let a : ℝ := m + 4 / (128 * r ^ 2) + 4 / (3 / 4)
  let b : ℝ := m + 8 / (8 * r)
  have ha : 0 < a := by dsimp only [a]; positivity
  have hb : 0 < b := by dsimp only [b]; positivity
  let e := min 1 (min ((128 * r ^ 2) ^ m / (2 * a)) ((8 * r) ^ m / (2 * b)))
  have he : 0 < e := by dsimp only [e]; positivity
  refine ⟨e, he, ?_⟩
  intro ε hε hεe
  have hbds : ε ≤ 1 ∧ ε ≤ (128 * r ^ 2) ^ m / (2 * a) ∧ ε ≤ (8 * r) ^ m / (2 * b) := by
    simpa only [e, le_min_iff] using hεe
  obtain ⟨hε1, hεa, hεb⟩ := hbds
  have hsq : ε ^ 2 ≤ ε := by nlinarith only [hε, hε1]
  have hella : 0 < 128 * r ^ 2 := by positivity
  have hs : 0 < 8 * r := by positivity
  have hfirst := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : ℝ) ≤ 4)) hella.le
  have hsecond := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : ℝ) ≤ 4)) (by norm_num : (0 : ℝ) ≤ 3 / 4)
  have hthird := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : ℝ) ≤ 4)) hs.le
  have hlinA := (le_div_iff₀ (show 0 < 2 * a by positivity)).mp hεa
  have hlinB := (le_div_iff₀ (show 0 < 2 * b by positivity)).mp hεb
  have hposA : 0 < (128 * r ^ 2) ^ m := pow_pos hella m
  have hposB : 0 < (8 * r) ^ m := pow_pos hs m
  have heA : a * ε = (m : ℝ) * ε + 4 * ε / (128 * r ^ 2) + 4 * ε / (3 / 4) := by dsimp only [a]; ring
  have heB : b * ε = (m : ℝ) * ε + 4 * ε / (8 * r) + 4 * ε / (8 * r) := by dsimp only [b]; ring
  constructor
  · nlinarith only [hfirst, hsecond, hlinA, hposA, heA]
  · nlinarith only [hthird, hlinB, hposB, heB]

end SingletonTransfer.CoreAxis
