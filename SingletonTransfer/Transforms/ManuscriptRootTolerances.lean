module

public import SingletonTransfer.Transforms.RootLinkPerturbation

/-! Elementary consequences of the three displayed manuscript tolerances. -/

@[expose] public section

namespace SingletonTransfer

theorem manuscript_root_tolerance_bounds {Q κ ρ ζ : ℝ}
    (hQ : 100 ≤ Q) (hρ : 0 < ρ)
    (hκ : ρ ≤ κ/(16*Q)) (hsmall : ρ ≤ 1/(1000*Q^5))
    (hζ : ρ ≤ ζ/(1000*Q^2)) :
    ρ ≤ 1/(100*Q) ∧ Q*ρ^2 ≤ κ^2/32 ∧
      (Q+1)*(27*Q^3*ρ) < 1 ∧ 36*Q^2*ρ ≤ ζ ∧ 64*Q*ρ ≤ ζ := by
  have hQ0 : 0 < Q := by linarith only [hQ]
  have hQ1 : 1 ≤ Q := by linarith only [hQ]
  have hpow1 : Q ≤ Q^5 := by
    simpa using (pow_le_pow_right₀ hQ1 (by decide : 1 ≤ 5))
  have hpow4 : Q^4 ≤ Q^5 := pow_le_pow_right₀ hQ1 (by decide)
  have hrQ : 1000*Q^5*ρ ≤ 1 := by
    have h := (le_div_iff₀ (by positivity : 0 < 1000*Q^5)).mp hsmall
    nlinarith only [h]
  have hr100 : ρ ≤ 1/(100*Q) := by
    apply (le_div_iff₀ (by positivity : 0 < 100*Q)).mpr
    have h := mul_le_mul_of_nonneg_right hpow1 hρ.le
    nlinarith only [h,hrQ,mul_nonneg hQ0.le hρ.le]
  have hrκ : Q*ρ ≤ κ/16 := by
    have h := (le_div_iff₀ (by positivity : 0 < 16*Q)).mp hκ
    nlinarith only [h]
  have hκ0 : 0 ≤ κ := by nlinarith only [hrκ,mul_pos hQ0 hρ]
  have hrmid : ρ ≤ Q*ρ := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hQ1) hρ.le]
  have hrκ' : ρ ≤ κ/16 := hrmid.trans hrκ
  have hsq : Q*ρ^2 ≤ κ^2/32 := by
    have h := mul_le_mul hrκ hrκ' hρ.le (by positivity : 0 ≤ κ/16)
    nlinarith only [h,sq_nonneg κ]
  have he : (Q+1)*(27*Q^3*ρ) < 1 := by
    have hbase : (Q+1)*Q^3 ≤ 2*Q^5 := by
      have h := mul_nonneg (sub_nonneg.mpr hQ1) (pow_nonneg hQ0.le 3)
      nlinarith only [h,hpow4]
    have h := mul_le_mul_of_nonneg_right hbase hρ.le
    nlinarith only [h,hrQ]
  have hζmul : 1000*Q^2*ρ ≤ ζ := by
    have h := (le_div_iff₀ (by positivity : 0 < 1000*Q^2)).mp hζ
    nlinarith only [h]
  have h36 : 36*Q^2*ρ ≤ ζ := by
    nlinarith only [hζmul,mul_nonneg (sq_nonneg Q) hρ.le]
  have h64 : 64*Q*ρ ≤ ζ := by
    have h := mul_nonneg (sub_nonneg.mpr hQ1) (mul_nonneg hQ0.le hρ.le)
    nlinarith only [h,hζmul,mul_nonneg hQ0.le hρ.le]
  exact ⟨hr100,hsq,he,h36,h64⟩

end SingletonTransfer
