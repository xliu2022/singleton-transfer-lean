module

public import SingletonTransfer.Weighted.HypergraphSectionEnergyNumeric

/-! # A finite positive sampling tolerance for the actual closure-cylinder estimates -/

@[expose] public section

namespace SingletonTransfer

theorem exists_closure_sampling_tolerance (m : ℕ) {s τ ξ : ℝ}
    (hs : 0 < s) (hτ : 0 < τ) (hξ : 0 < ξ) :
    ∃ e : ℝ, 0 < e ∧ ∀ δ : ℝ, 0 ≤ δ → δ ≤ e →
      δ ≤ s ∧ ((m + 1 : ℕ) : ℝ) * δ ≤ s ^ (m + 1) / 2 ∧
      128 * δ ^ 2 ≤ s ^ (m + 2) ∧ δ ≤ τ / 4 ∧
      2 * δ ^ 2 / (τ / 4) ^ 2 <
        (τ - δ) ^ (m + 1) - ((m + 1 : ℕ) : ℝ) * δ ∧
      ((m + 1 : ℕ) : ℝ) * δ + 8 * δ ^ 2 / τ < ξ * τ ^ m := by
  let h : ℝ := m + 1
  let A : ℝ := (τ / 2) ^ (m + 1)
  let B : ℝ := ξ * τ ^ m
  have hh : 0 < h := by dsimp [h]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  let e := min 1 (min s (min (τ / 4) (min (s ^ (m + 1) / (2 * h))
    (min (s ^ (m + 2) / 128) (min (A / (4 * h))
      (min (A * (τ / 4) ^ 2 / 8) (min (B / (4 * h)) (B * τ / 32))))))))
  have he : 0 < e := by
    dsimp [e]
    repeat' apply lt_min
    all_goals positivity
  refine ⟨e, he, ?_⟩
  intro δ hδ hδe
  have hb : δ ≤ 1 ∧ δ ≤ s ∧ δ ≤ τ / 4 ∧ δ ≤ s ^ (m + 1) / (2 * h) ∧
      δ ≤ s ^ (m + 2) / 128 ∧ δ ≤ A / (4 * h) ∧
      δ ≤ A * (τ / 4) ^ 2 / 8 ∧ δ ≤ B / (4 * h) ∧ δ ≤ B * τ / 32 := by
    simpa only [e, le_min_iff] using hδe
  obtain ⟨hδ1, hδs, hδτ, hs₁, hs₂, hA₁, hA₂, hB₁, hB₂⟩ := hb
  have hsq : δ ^ 2 ≤ δ := by nlinarith only [hδ, hδ1]
  have hs₁' := (le_div_iff₀ (show 0 < 2 * h by positivity)).mp hs₁
  have hs₂' := (le_div_iff₀ (by norm_num : (0 : ℝ) < 128)).mp hs₂
  have hA₁' := (le_div_iff₀ (show 0 < 4 * h by positivity)).mp hA₁
  have hA₂' := (le_div_iff₀ (by norm_num : (0 : ℝ) < 8)).mp hA₂
  have hB₁' := (le_div_iff₀ (show 0 < 4 * h by positivity)).mp hB₁
  have hB₂' := (le_div_iff₀ (by norm_num : (0 : ℝ) < 32)).mp hB₂
  have hAquad : 2 * δ ^ 2 / (τ / 4) ^ 2 ≤ A / 4 := by
    apply (div_le_iff₀ (sq_pos_of_pos (div_pos hτ (by norm_num)))).mpr
    nlinarith only [hsq, hA₂']
  have hBquad : 8 * δ ^ 2 / τ ≤ B / 4 := by
    apply (div_le_iff₀ hτ).mpr
    nlinarith only [hsq, hB₂']
  have hpower : A ≤ (τ - δ) ^ (m + 1) :=
    pow_le_pow_left₀ (by positivity) (by linarith only [hδτ, hτ]) (m + 1)
  have hcast : ((m + 1 : ℕ) : ℝ) = h := by simp only [Nat.cast_add, Nat.cast_one, h]
  rw [hcast]
  refine ⟨hδs, ?_, ?_, hδτ, ?_, ?_⟩
  · nlinarith only [hs₁']
  · nlinarith only [hsq, hs₂']
  · nlinarith only [hAquad, hA₁', hpower, hA]
  · change h * δ + 8 * δ ^ 2 / τ < B
    nlinarith only [hBquad, hB₁', hB]

theorem exists_uniform_sampling_order (k : ℕ) {e : ℝ} (he : 0 < e) :
    ∃ N : ℕ, 0 < N ∧ 4 * k ≤ N ∧ ∀ n : ℕ, N ≤ n →
      0 ≤ 2 * (k : ℝ) / n ∧ 2 * (k : ℝ) / n ≤ e := by
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * (k : ℝ) / e)
  refine ⟨max (4 * k) (M + 1), lt_of_lt_of_le (Nat.succ_pos M) (le_max_right _ _),
    le_max_left _ _, ?_⟩
  intro n hn
  have hMn : M + 1 ≤ n := (le_max_right _ _).trans hn
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hbound : 2 * (k : ℝ) / e < n := hM.trans_le (Nat.cast_le.mpr (by omega))
  have hmul := (div_lt_iff₀ he).mp hbound
  exact ⟨by positivity, (div_le_iff₀ hnpos).mpr (by linarith only [hmul])⟩

end SingletonTransfer
