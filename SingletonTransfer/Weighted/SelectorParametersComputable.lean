module

public import SingletonTransfer.Weighted.SelectorParameters

/-!
# Computing the original selector threshold with natural numbers

The reciprocal of the manuscript's `eta` is an integer `M`. Consequently
`t = h * M` and all ten entries in the maximum defining `Q` are integers.
The natural-number function `computedQ` therefore computes exactly the
original threshold, without rounding errors or increasing the bound.
-/

@[expose] public section

namespace SingletonTransfer.SelectorParameters

/-- The integer form of the mixing constant. -/
def Knat (k : ℕ) : ℕ := 3 * k * (k - 1) * k.choose 2

/-- The integer form of the moment correction. -/
def Anat (k : ℕ) : ℕ := 3 * k * (k.choose 3 + k.choose 4) + 1

/-- The integer form of the sampling offset. -/
def a0nat (k : ℕ) : ℕ := Anat k + k.choose 2 + 2

/-- The exact integer reciprocal of `eta`. -/
def M (k : ℕ) : ℕ := max (2 ^ (8 * k ^ 2 + 4)) (16 * (1 + 12 * Knat k))

/-- The original ten-term selector threshold, evaluated entirely in `Nat`. -/
def computedQ (k h : ℕ) : ℕ :=
  max (2 * k.choose 2) (max (2 * Anat k)
    (max ((k - 1) * (k - 2) + 1)
    (max (Knat k) (max (24 * Knat k ^ 2 * M k)
    (max (16 * Knat k ^ 4 * M k ^ 3)
    (max (2 * k.choose 2 * (h * M k) ^ (k + 1))
    (max (2 * k.choose 2 * a0nat k ^ 2)
    (max (2 * a0nat k ^ k) (2 * a0nat k)))))))))

theorem Knat_cast (k : ℕ) : (Knat k : ℝ) = K k := by
  simp [Knat, K, c]

theorem Anat_cast (k : ℕ) : (Anat k : ℝ) = MomentBounds.correction k := by
  simp [Anat, MomentBounds.correction]

theorem a0nat_cast (k : ℕ) : (a0nat k : ℝ) = a0 k := by
  simp [a0nat, a0, Anat_cast, c]

theorem M_pos (k : ℕ) : 0 < M k :=
  (pow_pos (by decide : 0 < (2 : ℕ)) _).trans_le (le_max_left _ _)

private theorem min_one_div_nat (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    min (1 / (a : ℝ)) (1 / (b : ℝ)) = 1 / (max a b : ℕ) := by
  rcases le_total a b with hab | hba
  · rw [max_eq_right hab]
    exact min_eq_right (one_div_le_one_div_of_le (Nat.cast_pos.mpr ha) (Nat.cast_le.mpr hab))
  · rw [max_eq_left hba]
    exact min_eq_left (one_div_le_one_div_of_le (Nat.cast_pos.mpr hb) (Nat.cast_le.mpr hba))

/-- The real parameter has an exact integral reciprocal for every arity. -/
theorem eta_eq_one_div_M (k : ℕ) : eta k = 1 / (M k : ℝ) := by
  have hexponent : -8 * (k : ℝ) ^ 2 - 4 = -((8 * k ^ 2 + 4 : ℕ) : ℝ) := by
    push_cast
    ring
  have hpower : (2 : ℝ) ^ (-8 * (k : ℝ) ^ 2 - 4) =
      1 / ((2 ^ (8 * k ^ 2 + 4) : ℕ) : ℝ) := by
    rw [hexponent, Real.rpow_neg (by norm_num), Real.rpow_natCast]
    simp only [Nat.cast_pow, Nat.cast_ofNat, one_div]
  have hdenominator : 16 * (1 + 12 * K k) = ((16 * (1 + 12 * Knat k) : ℕ) : ℝ) := by
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, Knat_cast]
  unfold eta M
  rw [hpower, hdenominator]
  exact min_one_div_nat _ _ (by positivity) (by positivity)

/-- The original ceiling defining the sampling size is an integer already. -/
theorem t_eq_mul_M (k h : ℕ) : t k h = h * M k := by
  rw [t, eta_eq_one_div_M]
  simp only [one_div, div_inv_eq_mul, ← Nat.cast_mul, Nat.ceil_natCast]

/-- Each real term in the original maximum is exactly the corresponding
natural-number term in `computedQ`. -/
theorem Qbound_eq_cast_computedQ (k h : ℕ) : Qbound k h = (computedQ k h : ℝ) := by
  unfold Qbound computedQ
  rw [eta_eq_one_div_M, t_eq_mul_M]
  simp only [Nat.cast_max, Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat,
    Nat.cast_one, Knat_cast, Anat_cast, a0nat_cast, c, one_div, inv_pow, div_inv_eq_mul]

/-- The executable threshold is exactly the manuscript's original `Q`. -/
theorem computedQ_eq (k h : ℕ) : computedQ k h = Q k h := by
  rw [Q, Qbound_eq_cast_computedQ, Nat.ceil_natCast]

end SingletonTransfer.SelectorParameters
