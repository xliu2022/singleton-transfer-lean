module

public import SingletonTransfer.Constructions.PrescribedRootPinning
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The displayed dyadic sample condition in the manuscript implies the
actual finite-probability budget for root pinning. -/

@[expose] public section

namespace SingletonTransfer.Palette

def manuscriptRootPinningSize (q m : ℕ) : ℕ := 1+(q+1)*m
noncomputable def manuscriptRootPinningTolerance (q m : ℕ) : ℝ :=
  1/(24*((q+1 : ℕ) : ℝ)^2*(m : ℝ)^2)

theorem exp_neg_le_inverse_two_pow_floor {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ ((2 : ℝ)^⌊x⌋₊)⁻¹ := by
  have hk : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx
  have hlog : Real.log (2 : ℝ) ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ)<2)
    norm_num at h
    exact h
  have hprod : (⌊x⌋₊ : ℝ)*Real.log 2 ≤ x :=
    (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)).trans (by simpa using hk)
  have h := Real.exp_le_exp.mpr (neg_le_neg hprod)
  rw [Real.exp_neg ((⌊x⌋₊ : ℝ)*Real.log 2),Real.exp_nat_mul,
    Real.exp_log (by norm_num : (0 : ℝ)<2)] at h
  exact h

theorem manuscriptRootPinningBudget {q m : ℕ} {κ : ℝ}
    (hκ : 0 < κ) (hm : 3 ≤ m) (hsize : 6/(κ^2/16) ≤ (m : ℝ))
    (htail : 3*(m : ℝ)/((2 : ℝ)^⌊(m : ℝ)*(κ^2/16)^2/8⌋₊) <
      1/(8*((q+1 : ℕ) : ℝ))) :
    0 < manuscriptRootPinningTolerance q m ∧
      3/(m : ℝ) ≤ (κ^2/16)/2 ∧
      3*(q+1 : ℕ)*(m : ℝ)*Real.exp (-(m : ℝ)*(κ^2/16)^2/8)+
        3*((q+1 : ℕ)*(m : ℝ))^2*manuscriptRootPinningTolerance q m < 1 := by
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hqR : (0 : ℝ) < (q+1 : ℕ) := Nat.cast_pos.mpr (by omega)
  have hξ : 0 < κ^2/16 := by positivity
  have hζ : 0 < manuscriptRootPinningTolerance q m := by
    unfold manuscriptRootPinningTolerance
    positivity
  refine ⟨hζ,?_,?_⟩
  · have h := (div_le_iff₀ hξ).mp hsize
    apply (div_le_iff₀ hmR).mpr
    nlinarith only [h]
  · have he := exp_neg_le_inverse_two_pow_floor
      (by positivity : 0 ≤ (m : ℝ)*(κ^2/16)^2/8)
    have hneg : -((m : ℝ)*(κ^2/16)^2/8)=-(m : ℝ)*(κ^2/16)^2/8 := by ring
    rw [hneg] at he
    have hfirst : 3*(m : ℝ)*Real.exp (-(m : ℝ)*(κ^2/16)^2/8) <
        1/(8*((q+1 : ℕ) : ℝ)) := by
      have h := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 3*(m : ℝ))
      exact h.trans_lt (by simpa only [div_eq_mul_inv] using htail)
    have hmult := mul_lt_mul_of_pos_left hfirst hqR
    have hcancel : ((q+1 : ℕ) : ℝ)*(1/(8*((q+1 : ℕ) : ℝ)))=1/8 := by
      field_simp
    rw [hcancel] at hmult
    have hsecond : 3*((q+1 : ℕ)*(m : ℝ))^2*manuscriptRootPinningTolerance q m=1/8 := by
      unfold manuscriptRootPinningTolerance
      field_simp
      ring
    rw [hsecond]
    nlinarith only [hmult]

end SingletonTransfer.Palette
