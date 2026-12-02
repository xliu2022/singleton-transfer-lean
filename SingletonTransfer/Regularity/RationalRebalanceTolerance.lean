module

public import SingletonTransfer.Regularity.ExplicitCoarseRebalance
public import Mathlib.Data.Rat.Cast.Order

/-! Rational arithmetic evaluates the exact source-rebalancing tolerance. -/

@[expose] public section

namespace SingletonTransfer.Regularity

def rationalCoarseRebalanceTolerance (c : ℕ) (γ ρ : ℚ) : ℚ :=
  min (γ^2/(8*((c : ℚ)+1)^2)) (γ^2*ρ/(8*((c : ℚ)+1)))

theorem rationalCoarseRebalanceTolerance_cast (c : ℕ) (γ ρ : ℚ) :
    (rationalCoarseRebalanceTolerance c γ ρ : ℝ) = coarseRebalanceTolerance c γ ρ := by
  simp only [rationalCoarseRebalanceTolerance,coarseRebalanceTolerance,Rat.cast_min,
    Rat.cast_div,Rat.cast_mul,Rat.cast_pow,Rat.cast_add,Rat.cast_natCast,
    Rat.cast_one,Rat.cast_ofNat]

theorem rationalCoarseRebalanceTolerance_pos (c : ℕ) {γ ρ : ℚ} (hγ : 0 < γ) (hρ : 0 < ρ) :
    0 < rationalCoarseRebalanceTolerance c γ ρ := by
  unfold rationalCoarseRebalanceTolerance
  exact lt_min (div_pos (sq_pos_of_pos hγ) (by positivity))
    (div_pos (mul_pos (sq_pos_of_pos hγ) hρ) (by positivity))

end SingletonTransfer.Regularity
