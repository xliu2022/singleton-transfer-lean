module

public import SingletonTransfer.Density.SamplingBounds

/-! Uniform numerical tail bounds after conditioning on any fixed number of positions. -/

@[expose] public section

namespace SingletonTransfer.SamplingBounds

theorem prefix_parameters {r ε m : ℝ} (hr : 0 ≤ r) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hm : 4*(r+1)/ε ≤ m) : 0 < m-r ∧ ε*m/2 ≤ ε*m-r := by
  have hmpos : 0 < m := (div_pos (by positivity) hε).trans_le hm
  have hmul := (div_le_iff₀ hε).mp hm
  have hcap := mul_le_mul_of_nonneg_left hε1 hmpos.le
  constructor <;> nlinarith only [hmul,hcap,hr]

theorem prefix_mean_margin {a p r ε m c : ℝ}
    (ha1 : a ≤ 1) (hpa : a ≤ p) (hr : 0 ≤ r)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hm : 4*(r+1)/ε ≤ m)
    (hc : c < (a-ε)*m) : ε*m/2 ≤ (m-r)*p-c := by
  obtain ⟨hmr,hmargin⟩ := prefix_parameters hr hε hε1 hm
  have h := mul_nonneg hmr.le (sub_nonneg.mpr hpa)
  have h' := mul_nonneg hr (sub_nonneg.mpr ha1)
  nlinarith only [hc,h,h',hmargin]

theorem prefix_tail_exponent {r ε m : ℝ} (hr : 0 ≤ r)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hm : 4*(r+1)/ε ≤ m) :
    Real.exp (-2*(ε*m/2)^2/(m-r)) ≤ Real.exp (-ε^2*m/2) := by
  have hmr := (prefix_parameters hr hε hε1 hm).1
  have hmpos : 0 < m := by linarith
  apply Real.exp_le_exp.mpr
  apply (div_le_iff₀ hmr).mpr
  have h := mul_nonneg (mul_nonneg (sq_nonneg ε) hmpos.le) hr
  nlinarith only [h]

theorem polynomial_exp_tail (r : ℕ) {c m : ℝ} (hc : 0 < c) (hm : 0 < m) :
    m^r * Real.exp (-(c*m)) ≤ ((r+1).factorial : ℝ)/(c^(r+1)*m) := by
  have hf : (0 : ℝ) < (r+1).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have ht := (div_le_iff₀ hf).mp
    (Real.pow_div_factorial_le_exp (c*m) (mul_nonneg hc.le hm.le) (r+1))
  rw [Real.exp_neg, ← div_eq_mul_inv,
    div_le_div_iff₀ (Real.exp_pos _) (mul_pos (pow_pos hc _) hm)]
  calc
    m^r * (c^(r+1)*m) = (c*m)^(r+1) := by rw [mul_pow, pow_succ m]; ring
    _ ≤ ((r+1).factorial : ℝ) * Real.exp (c*m) := by simpa only [mul_comm] using ht

end SingletonTransfer.SamplingBounds
