module

public import SingletonTransfer.Regularity.RationalRankIterationBudget

/-! The executable rational schedule satisfies the original real-valued rank iteration contract. -/

@[expose] public section

namespace SingletonTransfer.Regularity

theorem rationalRankIterationBudget_real (k c : ℕ) {ν ρ : ℚ} (hν : 0 < ν) (hρ : 0 < ρ) :
    let L := rationalRankIterationLength k c ν
    let m₀ := rationalRankMinClasses k c ν
    let ξ : ℝ := rationalRankRepairTolerance k c ν
    let ε : ℝ := rationalRankDiscardTolerance k c ν ρ
    0 < L ∧ 0 < m₀ ∧ k ≤ m₀ ∧ 2*k.choose 2 ≤ m₀ ∧
      0 < ξ ∧ 0 < ε ∧ ε < 1 ∧
      (L : ℝ)*ε < min (1/4) ((ρ : ℝ)/2) ∧
      (c : ℝ) < rankRepairedGain k c ν*L ∧
      ∀ m : ℕ, m₀ ≤ m →
        2*c*((k : ℝ)*ξ+(k.choose 2 : ℝ)/m) ≤ rankRepairedGain k c ν := by
  obtain ⟨hL,hm,hk,hcol,hξ,hε,hε1,hsum,hcap,hbudget⟩ := rationalRankIterationBudget_spec k c hν hρ
  refine ⟨hL,hm,hk,hcol,Rat.cast_pos.mpr hξ,Rat.cast_pos.mpr hε,?_,?_,?_,?_⟩
  · have hh := (Rat.cast_lt (K := ℝ)).mpr hε1
    simpa only [Rat.cast_one] using hh
  · have hh := (Rat.cast_lt (K := ℝ)).mpr hsum
    simpa only [Rat.cast_mul,Rat.cast_natCast,Rat.cast_min,Rat.cast_div,
      Rat.cast_one,Rat.cast_ofNat] using hh
  · have hh := (Rat.cast_lt (K := ℝ)).mpr hcap
    simpa only [Rat.cast_mul,Rat.cast_natCast,rationalRankRepairedGain_cast] using hh
  · intro m hm
    have hh := (Rat.cast_le (K := ℝ)).mpr (hbudget m hm)
    simpa only [Rat.cast_mul,Rat.cast_add,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat,
      rationalRankRepairedGain_cast] using hh

end SingletonTransfer.Regularity
