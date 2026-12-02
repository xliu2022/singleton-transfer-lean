module

public import SingletonTransfer.Transforms.Psi

/-! Strict numerical margins for the one-step mixed tree embedding. -/

@[expose] public section

namespace SingletonTransfer

/-- Above Ψ₁(α), one can choose an intermediate host density, a strictly
larger child density, and a common-neighbourhood fraction with positive slack. -/
theorem exists_psi_one_step_margins {α d : ℝ} (hα : α < 1)
    (hd : psi 1 α < d) (hd1 : d < 1) :
    ∃ c a w₀ : ℝ, 0 < w₀ ∧ w₀ < c ∧ c < d ∧ d < 1 ∧
      α < a ∧ a < 1 ∧ (1-a)*w₀ > 1-d := by
  have hden : 0 < 2-α := by linarith
  rw [psi_one_parameter hα.le] at hd
  have hmain : (1 : ℝ) < d*(2-α) := (div_lt_iff₀ hden).mp hd
  have hαden : 0 < 1-α := sub_pos.mpr hα
  have hlow : (1-d)/(1-α) < d := (div_lt_iff₀ hαden).mpr (by nlinarith)
  obtain ⟨w₀, hwlow, hwd⟩ := exists_between hlow
  have hw0 : 0 < w₀ := (div_pos (sub_pos.mpr hd1) hαden).trans hwlow
  obtain ⟨c, hwc, hcd⟩ := exists_between hwd
  have hprod : 1-d < w₀*(1-α) := (div_lt_iff₀ hαden).mp hwlow
  have hfrac : (1-d)/w₀ < 1-α := (div_lt_iff₀ hw0).mpr (by nlinarith)
  have htop : α < 1-(1-d)/w₀ := by linarith
  obtain ⟨a, hαa, hatop⟩ := exists_between htop
  have ha1 : a < 1 := by
    have hp := div_pos (sub_pos.mpr hd1) hw0
    linarith
  have hlast : 1-d < (1-a)*w₀ := (div_lt_iff₀ hw0).mp (by linarith : (1-d)/w₀ < 1-a)
  exact ⟨c,a,w₀,hw0,hwc,hcd,hd1,hαa,ha1,hlast⟩

end SingletonTransfer
