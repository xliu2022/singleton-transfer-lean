module

public import SingletonTransfer.Regularity.ColourPacking

/-!
# Uniform budgets for colour packing

The number of new bins is chosen from the old-colour bound and the permitted
decoding loss before any actual source size or colour distribution is given.
The same number is also a sufficient ambient-size threshold for the packing
error alone.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

/-- The integer packing loss has arbitrarily small ambient proportion when
both the number of bins and the ambient size meet the displayed budgets. -/
theorem colourPacking_bound_le {c M n N : ℕ} {ρ : ℝ}
    (hM : 0 < M) (hn : n ≤ N) (hN : M ≤ N)
    (hbudget : (2 * c : ℝ) ≤ ρ * M) :
    ((c * (n / M + 1) : ℕ) : ℝ) ≤ ρ * N := by
  have hvolume : M * (n / M + 1) ≤ 2 * N := by
    have hdiv := Nat.mul_div_le n M
    nlinarith
  have hvolumeR : (M : ℝ) * ((n / M + 1 : ℕ) : ℝ) ≤ 2 * N := by
    exact_mod_cast hvolume
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  apply (mul_le_mul_iff_right₀ hMR).mp
  calc
    (M : ℝ) * ((c * (n / M + 1) : ℕ) : ℝ) =
        (c : ℝ) * ((M : ℝ) * ((n / M + 1 : ℕ) : ℝ)) := by push_cast; ring
    _ ≤ (c : ℝ) * (2 * N) := mul_le_mul_of_nonneg_left hvolumeR (Nat.cast_nonneg _)
    _ = (2 * c : ℝ) * N := by ring
    _ ≤ (ρ * M) * N := mul_le_mul_of_nonneg_right hbudget (Nat.cast_nonneg _)
    _ = (M : ℝ) * (ρ * N) := by ring

/-- The packing error has the explicit ambient fraction `2 * c / M`.
The source may be smaller than the ambient set. -/
theorem colourPacking_bound_le_ratio {c M n N : ℕ}
    (hM : 0 < M) (hn : n ≤ N) (hN : M ≤ N) :
    ((c * (n / M + 1) : ℕ) : ℝ) ≤ (2 * c / M : ℝ) * N := by
  apply colourPacking_bound_le hM hn hN
  rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hM.ne')]

/-- Choose the bin count before the actual colour count, ambient size,
source size, or colour distribution. Arbitrarily many bins may be required
in advance via `M₀`. -/
theorem exists_colourPacking_parameters (b M₀ : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ M : ℕ, 0 < M ∧ M₀ ≤ M ∧ (2 * b : ℝ) ≤ ρ * M ∧
      ∀ c n N : ℕ, c ≤ b → n ≤ N → M ≤ N →
        ((c * (n / M + 1) : ℕ) : ℝ) ≤ ρ * N := by
  obtain ⟨K, hK⟩ := exists_nat_gt ((2 * b : ℝ) / ρ)
  let M := max (M₀ + 1) K
  have hMlower : M₀ + 1 ≤ M := Nat.le_max_left _ _
  have hM : 0 < M := by omega
  have hbudget : (2 * b : ℝ) ≤ ρ * M := by
    have hKM : (K : ℝ) ≤ M := by exact_mod_cast (Nat.le_max_right (M₀ + 1) K)
    have h := (div_le_iff₀ hρ).mp (hK.le.trans hKM)
    simpa only [mul_comm] using h
  refine ⟨M, hM, by omega, hbudget, ?_⟩
  intro c n N hcb hn hN
  apply colourPacking_bound_le hM hn hN
  have hcbR : (c : ℝ) ≤ b := by exact_mod_cast hcb
  exact (mul_le_mul_of_nonneg_left hcbR (by norm_num : (0 : ℝ) ≤ 2)).trans hbudget

/-- Divisibility can be imposed before any later regularity tolerance or
host is specified, without changing the uniform packing-error conclusion. -/
theorem exists_colourPacking_parameters_divisible (b M₀ D : ℕ) (hD : 0 < D)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ M : ℕ, 0 < M ∧ M₀ ≤ M ∧ D ∣ M ∧ (2 * b : ℝ) ≤ ρ * M ∧
      ∀ c n N : ℕ, c ≤ b → n ≤ N → M ≤ N →
        ((c * (n / M + 1) : ℕ) : ℝ) ≤ ρ * N := by
  obtain ⟨K, hK, hKlower, hbudget, _⟩ := exists_colourPacking_parameters b M₀ hρ
  let M := D * K
  have hM : 0 < M := Nat.mul_pos hD hK
  have hKM : K ≤ M := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right K (Nat.succ_le_iff.mpr hD)
  have hbudgetM : (2 * b : ℝ) ≤ ρ * M := by
    have hKMR : (K : ℝ) ≤ M := by exact_mod_cast hKM
    exact hbudget.trans (mul_le_mul_of_nonneg_left hKMR hρ.le)
  refine ⟨M, hM, hKlower.trans hKM, ⟨K, rfl⟩, hbudgetM, ?_⟩
  intro c n N hcb hn hN
  apply colourPacking_bound_le hM hn hN
  have hcbR : (c : ℝ) ≤ b := by exact_mod_cast hcb
  exact (mul_le_mul_of_nonneg_left hcbR (by norm_num : (0 : ℝ) ≤ 2)).trans hbudgetM

end SingletonTransfer.Regularity
