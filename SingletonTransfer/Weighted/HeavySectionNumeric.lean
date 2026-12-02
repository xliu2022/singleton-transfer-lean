module

public import SingletonTransfer.Weighted.Kernel
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The scalar estimate for a heavy coordinate section

The spectral lower bound and the fourth-moment inequality imply the
manuscript's exact constant. All variables are real scalars; no probability
or projection facts are assumed beyond the displayed inequalities.
-/

@[expose] public section

namespace SingletonTransfer.WeightedKernel

theorem heavySection_cube_bound {ρ M α W : ℝ}
    (hρ : 0 < ρ) (hα : 24 * ρ ^ 2 ≤ α)
    (hspectral : α ^ 2 ≤ ρ * W + ρ ^ 2 * α) (hW : 0 ≤ W)
    (hholder : W ^ 4 ≤ α ^ 3 * (M ^ 2 * W + 3 * W ^ 2)) :
    α ^ 3 ≤ 16 * ρ ^ 3 * M ^ 2 := by
  have hαpos : 0 < α := lt_of_lt_of_le (by positivity) hα
  have hα0 : 0 ≤ α := le_of_lt hαpos
  have hsmall : 2 * ρ ^ 2 ≤ α :=
    (mul_le_mul_of_nonneg_right (by norm_num : (2 : ℝ) ≤ 24) (sq_nonneg ρ)).trans hα
  have hsmallmul := mul_le_mul_of_nonneg_right hsmall hα0
  have hlower : α ^ 2 ≤ 2 * ρ * W := by
    nlinarith only [hspectral, hsmallmul]
  have hWpos : 0 < W := by
    by_contra hn
    have hw0 : W = 0 := le_antisymm (le_of_not_gt hn) hW
    rw [hw0] at hlower
    nlinarith only [hlower, sq_pos_of_pos hαpos]
  have hsq : α ^ 4 ≤ 4 * ρ ^ 2 * W ^ 2 := by
    calc
      α ^ 4 = (α ^ 2) ^ 2 := by ring
      _ ≤ (2 * ρ * W) ^ 2 := pow_le_pow_left₀ (sq_nonneg α) hlower 2
      _ = 4 * ρ ^ 2 * W ^ 2 := by ring
  have hαmul := mul_le_mul_of_nonneg_right hα (pow_nonneg hα0 3)
  have hsixmul : (4 * ρ ^ 2) * (6 * α ^ 3) ≤ (4 * ρ ^ 2) * W ^ 2 := by
    calc
      (4 * ρ ^ 2) * (6 * α ^ 3) = (24 * ρ ^ 2) * α ^ 3 := by ring
      _ ≤ α * α ^ 3 := hαmul
      _ = α ^ 4 := by ring
      _ ≤ (4 * ρ ^ 2) * W ^ 2 := hsq
  have hsix : 6 * α ^ 3 ≤ W ^ 2 :=
    (mul_le_mul_iff_of_pos_left (by positivity : 0 < 4 * ρ ^ 2)).mp hsixmul
  have hdivmul : W * W ^ 3 ≤ W * (α ^ 3 * M ^ 2 + 3 * α ^ 3 * W) := by
    calc
      W * W ^ 3 = W ^ 4 := by ring
      _ ≤ α ^ 3 * (M ^ 2 * W + 3 * W ^ 2) := hholder
      _ = W * (α ^ 3 * M ^ 2 + 3 * α ^ 3 * W) := by ring
  have hdiv : W ^ 3 ≤ α ^ 3 * M ^ 2 + 3 * α ^ 3 * W :=
    (mul_le_mul_iff_of_pos_left hWpos).mp hdivmul
  have hsixW := mul_le_mul_of_nonneg_right hsix hW
  have hWcube : W ^ 3 ≤ 2 * α ^ 3 * M ^ 2 := by
    ring_nf at hdiv hsixW ⊢
    linarith only [hdiv, hsixW]
  have hfinal : α ^ 3 * α ^ 3 ≤ α ^ 3 * (16 * ρ ^ 3 * M ^ 2) := by
    calc
      α ^ 3 * α ^ 3 = (α ^ 2) ^ 3 := by ring
      _ ≤ (2 * ρ * W) ^ 3 := pow_le_pow_left₀ (sq_nonneg α) hlower 3
      _ = (8 * ρ ^ 3) * W ^ 3 := by ring
      _ ≤ (8 * ρ ^ 3) * (2 * α ^ 3 * M ^ 2) :=
        mul_le_mul_of_nonneg_left hWcube (by positivity)
      _ = α ^ 3 * (16 * ρ ^ 3 * M ^ 2) := by ring
  exact (mul_le_mul_iff_of_pos_left (pow_pos hαpos 3)).mp hfinal

/-- The exact `1/4` lower bound for the maximum section measure. -/
theorem heavySection_numeric {ρ M α W : ℝ}
    (hρ : 0 < ρ) (hM : 0 ≤ M) (hα : 24 * ρ ^ 2 ≤ α)
    (hspectral : α ^ 2 ≤ ρ * W + ρ ^ 2 * α) (hW : 0 ≤ W)
    (hholder : W ^ 4 ≤ α ^ 3 * (M ^ 2 * W + 3 * W ^ 2)) :
    (1 / 4 : ℝ) * (α / ρ) ^ (3 / 2 : ℝ) ≤ M := by
  have hc := heavySection_cube_bound hρ hα hspectral hW hholder
  have hα0 : 0 ≤ α := (by positivity : 0 ≤ 24 * ρ ^ 2).trans hα
  have hratio : 0 ≤ α / ρ := div_nonneg hα0 (le_of_lt hρ)
  have hpow : ((α / ρ) ^ (3 / 2 : ℝ)) ^ 2 = (α / ρ) ^ 3 := by
    rw [← Real.rpow_mul_natCast hratio]
    norm_num
  have hdiv : (α / ρ) ^ 3 ≤ 16 * M ^ 2 := by
    rw [div_pow]
    apply (div_le_iff₀ (pow_pos hρ 3)).mpr
    calc
      α ^ 3 ≤ 16 * ρ ^ 3 * M ^ 2 := hc
      _ = (16 * M ^ 2) * ρ ^ 3 := by ring
  apply le_of_sq_le_sq _ hM
  rw [mul_pow, hpow]
  nlinarith only [hdiv]

end SingletonTransfer.WeightedKernel
