module

public import SingletonTransfer.Palette.DirectedSelectorScalars
public import SingletonTransfer.Transforms.Psi

/-! A fixed rational guard-sampling margin lies below every transformed directed density. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Palette

def directedGuardSampleLevel (q : ℕ) : ℝ :=
  ((1-directedGuardDeficit q)+psi q 0)/2

theorem directedGuardMargin (q : ℕ) (hq : 1 ≤ q) :
    0 ≤ 1-directedGuardDeficit q ∧
      1-directedGuardDeficit q < directedGuardSampleLevel q ∧
      directedGuardSampleLevel q ≤ 1 ∧
      directedGuardSampleLevel q < psi q 0 := by
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hden : (0 : ℝ) < 2*(q : ℝ)+1 := by positivity
  have hr : directedGuardDeficit q ≤ 1 := by
    unfold directedGuardDeficit
    exact (div_le_iff₀ hden).mpr (by linarith only [hqr])
  have hgap : 1-directedGuardDeficit q < psi q 0 := by
    have hh : (1 : ℝ)/(1+(q : ℝ)) < 2/(2*(q : ℝ)+1) := by
      apply (div_lt_div_iff₀ (by positivity) hden).mpr
      linarith
    simp only [psi,sub_zero,mul_one,directedGuardDeficit]
    linarith only [hh]
  have htop : psi q 0 ≤ 1 := psi_le_one q (by norm_num)
  dsimp only [directedGuardSampleLevel]
  exact ⟨by linarith only [hr],by linarith only [hgap],
    by linarith only [hgap,htop],by linarith only [hgap]⟩

end SingletonTransfer.Palette
