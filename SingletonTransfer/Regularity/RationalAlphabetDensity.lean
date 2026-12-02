module

public import SingletonTransfer.Regularity.RationalReducedCountingParameters

/-! Every natural alphabet has an explicit positive rational completion. -/

@[expose] public section

namespace SingletonTransfer.Regularity.PartiteComplex

/-- Zero alphabet requests are completed by one color. -/
def rationalAlphabetDensity (a : ℕ → ℕ) (j : ℕ) : ℚ := 1 / (max 1 (a j) : ℕ)

theorem rationalAlphabetDensity_pos (a : ℕ → ℕ) (j : ℕ) :
    0 < rationalAlphabetDensity a j := div_pos zero_lt_one
  (Nat.cast_pos.mpr (Nat.zero_lt_one.trans_le (le_max_left _ _)))

theorem rationalAlphabetDensity_le_one (a : ℕ → ℕ) (j : ℕ) :
    rationalAlphabetDensity a j ≤ 1 := by
  unfold rationalAlphabetDensity
  exact (div_le_one (Nat.cast_pos.mpr (Nat.zero_lt_one.trans_le (le_max_left _ _)))).mpr
    (Nat.one_le_cast.mpr (le_max_left _ _))

theorem rationalAlphabetDensity_cast (a : ℕ → ℕ) (j : ℕ) (ha : 0 < a j) :
    (rationalAlphabetDensity a j : ℝ) = (a j : ℝ)⁻¹ := by
  simp only [rationalAlphabetDensity, max_eq_right (Nat.succ_le_iff.mpr ha),
    one_div, Rat.cast_inv, Rat.cast_natCast]

open scoped BigOperators
universe u
variable {J : Type u} [Fintype J] [DecidableEq J]

omit [DecidableEq J] in
theorem rationalLowerProduct_pos (k : ℕ) (a : ℕ → ℕ) :
    0 < rationalLowerProduct (J := J) k (rationalAlphabetDensity a) :=
  Finset.prod_pos fun Y _ => rationalAlphabetDensity_pos a Y.card

omit [DecidableEq J] in
theorem rationalReducedLowerTolerance_pos (k : ℕ) (a : ℕ → ℕ) :
    0 < rationalReducedLowerTolerance (J := J) k (rationalAlphabetDensity a) :=
  rationalLowerTolerance_pos _ (rationalLowerProduct_pos k a)

end SingletonTransfer.Regularity.PartiteComplex
