module

public import SingletonTransfer.Weighted.ChannelDeviation
public import SingletonTransfer.Weighted.HeavySectionNumeric

/-! # Scalar consequences of the proved event and moment bounds -/

@[expose] public section

namespace SingletonTransfer.WeightedKernel

theorem event_firstEnergy_numeric {s P ρ ε S Q E W : ℝ}
    (hs : 0 < s) (hP : 0 < P) (hρ : 0 < ρ) (hρsmall : ρ ≤ 1 / 4)
    (hlarge : 1024 * ρ ^ 2 ≤ s) (herror : 64 * ε ^ 2 ≤ s * P)
    (hdeviation : (S - s * P) ^ 2 ≤ ε ^ 2 * s * P)
    (hsecond : S ^ 2 ≤ P * Q)
    (hspectral : Q ≤ ρ * E + ρ ^ 2 * S)
    (hupper : E ≤ 4 * P * W + 4 * ε ^ 2 * s) :
    s ^ 2 ≤ 8 * ρ * W := by
  have hsP : 0 < s * P := mul_pos hs hP
  have herrorScaled := mul_le_mul_of_nonneg_right herror hsP.le
  have hdev : (S - s * P) ^ 2 ≤ (s * P / 8) ^ 2 := by
    nlinarith only [hdeviation, herrorScaled]
  have habs := abs_le_of_sq_le_sq' hdev (by positivity : 0 ≤ s * P / 8)
  have hSlow : 7 / 8 * s * P ≤ S := by linarith only [habs.1]
  have hShigh : S ≤ 9 / 8 * s * P := by linarith only [habs.2]
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ (7 / 8 : ℝ) * s * P) hSlow 2
  have hQmul : P * ((49 / 64 : ℝ) * s ^ 2 * P) ≤ P * Q := by
    nlinarith only [hsq, hsecond]
  have hQ := (mul_le_mul_iff_of_pos_left hP).mp hQmul
  have htop := mul_le_mul_of_nonneg_left hupper hρ.le
  have hSρ := mul_le_mul_of_nonneg_left hShigh (sq_nonneg ρ)
  have hεmul := mul_le_mul_of_nonneg_right herror (mul_nonneg hρ.le hs.le)
  have hρmul := mul_le_mul_of_nonneg_right hρsmall (mul_nonneg (sq_nonneg s) hP.le)
  have hresidual : 4 * ρ * ε ^ 2 * s ≤ s ^ 2 * P / 64 := by
    nlinarith only [hεmul, hρmul]
  have hsmallmul := mul_le_mul_of_nonneg_right hlarge hsP.le
  have hlinks : (9 / 8 : ℝ) * ρ ^ 2 * s * P ≤ s ^ 2 * P / 64 := by
    nlinarith only [hsmallmul, mul_nonneg (sq_nonneg s) hP.le]
  have hfinal : P * s ^ 2 ≤ P * (8 * ρ * W) := by
    nlinarith only [hQ, hspectral, htop, hSρ, hresidual, hlinks,
      mul_nonneg (sq_nonneg s) hP.le]
  exact (mul_le_mul_iff_of_pos_left hP).mp hfinal

theorem heavySection_energy_cube_bound {ρ M s W : ℝ}
    (hρ : 0 < ρ) (hlarge : 1024 * ρ ^ 2 ≤ s)
    (hlower : s ^ 2 ≤ 8 * ρ * W) (hW : 0 ≤ W)
    (hholder : W ^ 4 ≤ s ^ 3 * (M ^ 2 * W + 3 * W ^ 2)) :
    s ^ 3 ≤ 1024 * ρ ^ 3 * M ^ 2 := by
  have hs : 0 < s := lt_of_lt_of_le (by positivity) hlarge
  have hWpos : 0 < W := by
    by_contra hn
    have hz : W = 0 := le_antisymm (le_of_not_gt hn) hW
    rw [hz] at hlower
    nlinarith only [hlower, sq_pos_of_pos hs]
  have hsq : s ^ 4 ≤ 64 * ρ ^ 2 * W ^ 2 := by
    calc
      s ^ 4 = (s ^ 2) ^ 2 := by ring
      _ ≤ (8 * ρ * W) ^ 2 := pow_le_pow_left₀ (sq_nonneg s) hlower 2
      _ = _ := by ring
  have hsmall : 384 * ρ ^ 2 ≤ s := by nlinarith only [hlarge, sq_nonneg ρ]
  have hscaled := mul_le_mul_of_nonneg_right hsmall (pow_nonneg hs.le 3)
  have hsixmul : (64 * ρ ^ 2) * (6 * s ^ 3) ≤ (64 * ρ ^ 2) * W ^ 2 := by
    nlinarith only [hscaled, hsq]
  have hsix : 6 * s ^ 3 ≤ W ^ 2 :=
    (mul_le_mul_iff_of_pos_left (by positivity : 0 < 64 * ρ ^ 2)).mp hsixmul
  have hdivmul : W * W ^ 3 ≤ W * (s ^ 3 * M ^ 2 + 3 * s ^ 3 * W) := by
    nlinarith only [hholder]
  have hdiv := (mul_le_mul_iff_of_pos_left hWpos).mp hdivmul
  have hsixW := mul_le_mul_of_nonneg_right hsix hW
  have hcube : W ^ 3 ≤ 2 * s ^ 3 * M ^ 2 := by nlinarith only [hdiv, hsixW]
  have hfinal : s ^ 3 * s ^ 3 ≤ s ^ 3 * (1024 * ρ ^ 3 * M ^ 2) := by
    calc
      s ^ 3 * s ^ 3 = (s ^ 2) ^ 3 := by ring
      _ ≤ (8 * ρ * W) ^ 3 := pow_le_pow_left₀ (sq_nonneg s) hlower 3
      _ = (512 * ρ ^ 3) * W ^ 3 := by ring
      _ ≤ (512 * ρ ^ 3) * (2 * s ^ 3 * M ^ 2) :=
        mul_le_mul_of_nonneg_left hcube (by positivity)
      _ = _ := by ring
  exact (mul_le_mul_iff_of_pos_left (pow_pos hs 3)).mp hfinal

theorem heavySection_energy_numeric {ρ M s W : ℝ}
    (hρ : 0 < ρ) (hM : 0 ≤ M) (hlarge : 1024 * ρ ^ 2 ≤ s)
    (hlower : s ^ 2 ≤ 8 * ρ * W) (hW : 0 ≤ W)
    (hholder : W ^ 4 ≤ s ^ 3 * (M ^ 2 * W + 3 * W ^ 2)) :
    (1 / 64 : ℝ) * (s / ρ) ^ (3 / 2 : ℝ) ≤ M := by
  have hc := heavySection_energy_cube_bound hρ hlarge hlower hW hholder
  have hs0 : 0 ≤ s := (by positivity : 0 ≤ 1024 * ρ ^ 2).trans hlarge
  have hratio : 0 ≤ s / ρ := div_nonneg hs0 hρ.le
  have hpow : ((s / ρ) ^ (3 / 2 : ℝ)) ^ 2 = (s / ρ) ^ 3 := by
    rw [← Real.rpow_mul_natCast hratio]
    norm_num
  have hdiv : (s / ρ) ^ 3 ≤ 1024 * M ^ 2 := by
    rw [div_pow]
    apply (div_le_iff₀ (pow_pos hρ 3)).mpr
    nlinarith only [hc]
  apply le_of_sq_le_sq _ hM
  rw [mul_pow, hpow]
  nlinarith only [hdiv, sq_nonneg M]

end SingletonTransfer.WeightedKernel
