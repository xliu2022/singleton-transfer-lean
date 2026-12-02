module

public import SingletonTransfer.Transforms.TernaryDegreeBalance

/-! Computable rational stationary points for arbitrarily large ternary parameters. -/

@[expose] public section

namespace SingletonTransfer

def ternaryThresholdParameter (A B l : ℕ) : ℕ := 1 + 2 * B * l * (1+A*l)

def ternaryThresholdRoot (A B l : ℕ) : ℚ :=
  (A : ℚ) / (A + 2*B*(1+(A : ℚ)*l)^2)

def ternaryThresholdValue (A B l : ℕ) : ℚ :=
  1 - 2 * ternaryThresholdRoot A B l -
    (ternaryThresholdParameter A B l - 2 : ℚ) * (ternaryThresholdRoot A B l)^2

theorem ternaryThresholdParameter_lower (A B l : ℕ) (hB : 0 < B) :
    1+2*l ≤ ternaryThresholdParameter A B l := by
  have hfirst : 2*l ≤ 2*B*l := by
    have h := Nat.mul_le_mul_right l (Nat.mul_le_mul_left 2 hB)
    simpa using h
  have hlast : 2*B*l ≤ 2*B*l*(1+A*l) :=
    Nat.le_mul_of_pos_right _ (by omega)
  exact Nat.add_le_add_left (hfirst.trans hlast) 1

theorem ternaryThresholdRoot_den_pos (A B l : ℕ) (hB : 0 < B) :
    (0 : ℚ) < A + 2*B*(1+(A : ℚ)*l)^2 := by
  have hBr : (0 : ℚ) < B := Nat.cast_pos.mpr hB
  positivity

theorem ternaryThresholdRoot_nonneg (A B l : ℕ) (hB : 0 < B) :
    0 ≤ ternaryThresholdRoot A B l :=
  div_nonneg (Nat.cast_nonneg _) (ternaryThresholdRoot_den_pos A B l hB).le

theorem ternaryThresholdRoot_mass_lt_one (A B l : ℕ) (hB : 0 < B) :
    (ternaryThresholdParameter A B l : ℚ) * ternaryThresholdRoot A B l < 1 := by
  have hden := ternaryThresholdRoot_den_pos A B l hB
  have hBr : (0 : ℚ) < B := Nat.cast_pos.mpr hB
  have hpos : (0 : ℚ) < 2*B*(1+(A : ℚ)*l) := by positivity
  unfold ternaryThresholdRoot
  rw [← mul_div_assoc]
  apply (div_lt_one hden).mpr
  simp only [ternaryThresholdParameter, Nat.cast_add, Nat.cast_one, Nat.cast_mul,
    Nat.cast_ofNat]
  nlinarith only [hpos]

/-- The rational root solves the actual stationarity equation exactly. -/
theorem ternaryThresholdRoot_equation (A B l : ℕ) (hB : 0 < B) :
    ((A : ℚ)/B) * (1-(ternaryThresholdParameter A B l : ℚ) *
      ternaryThresholdRoot A B l)^2 =
        2 * ternaryThresholdRoot A B l * (1-ternaryThresholdRoot A B l) := by
  have hBr : (B : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hB)
  have hden := ne_of_gt (ternaryThresholdRoot_den_pos A B l hB)
  unfold ternaryThresholdRoot
  simp only [ternaryThresholdParameter, Nat.cast_add, Nat.cast_one, Nat.cast_mul,
    Nat.cast_ofNat]
  field_simp
  ring

end SingletonTransfer
