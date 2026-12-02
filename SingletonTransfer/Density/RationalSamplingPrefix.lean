module

public import SingletonTransfer.Density.SamplingPrefixParameters
public import Mathlib.Data.Rat.Floor

/-! Executable rational sample orders for the polynomial exponential tail budget. -/

@[expose] public section

namespace SingletonTransfer.SamplingBounds

def prefixSampleThreshold (r c : ℕ) (ε : ℚ) : ℚ :=
  max (4*((r : ℚ)+1)/ε)
    (8*((c : ℚ)+1)*(r+1).factorial/(ε^2/2)^(r+1))

def prefixSampleBound (r c : ℕ) (ε : ℚ) : ℕ :=
  ⌊prefixSampleThreshold r c ε⌋₊+1

theorem prefixSampleBound_gt (r c : ℕ) (ε : ℚ) :
    prefixSampleThreshold r c ε < (prefixSampleBound r c ε : ℚ) := by
  simpa only [prefixSampleBound, Nat.cast_add, Nat.cast_one] using
    Nat.lt_floor_add_one (prefixSampleThreshold r c ε)

theorem prefixSampleBound_spec (r c b : ℕ) {ε : ℚ} (hε : 0 < ε)
    (m : ℕ) (hm : prefixSampleBound r c ε ≤ m) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 0 < n ∧
        4*((r : ℝ)+1)/(ε : ℝ) ≤ m ∧
        (m : ℝ)^2/n + (c : ℝ)*(m : ℝ)^r*
          (δ+(b : ℝ)/n+Real.exp (-(ε : ℝ)^2*(m : ℝ)/2)) < 1 := by
  have hεR : (0 : ℝ) < ε := Rat.cast_pos.mpr hε
  let a : ℝ := (ε : ℝ)^2/2
  have ha : 0 < a := by dsimp [a]; positivity
  have hpow : 0 < a^(r+1) := pow_pos ha _
  have hfac : (0 : ℝ) < (r+1).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hM : max (4*((r : ℝ)+1)/(ε : ℝ))
      (8*((c : ℝ)+1)*(r+1).factorial/a^(r+1)) < (prefixSampleBound r c ε : ℝ) := by
    have hh := (Rat.cast_lt (K := ℝ)).mpr (prefixSampleBound_gt r c ε)
    simpa only [prefixSampleThreshold, Rat.cast_max, Rat.cast_div, Rat.cast_mul,
      Rat.cast_add, Rat.cast_natCast, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat, a] using hh
  have hMm : (prefixSampleBound r c ε : ℝ) ≤ m := Nat.cast_le.mpr hm
  have hcond : 4*((r : ℝ)+1)/(ε : ℝ) < m :=
    (lt_of_le_of_lt (le_max_left _ _) hM).trans_le hMm
  have hsize : 8*((c : ℝ)+1)*(r+1).factorial/a^(r+1) < m :=
    (lt_of_le_of_lt (le_max_right _ _) hM).trans_le hMm
  have hmpos : (0 : ℝ) < m := (div_pos (by positivity) hεR).trans hcond
  have hlarge : 8*((c : ℝ)+1)*(r+1).factorial < a^(r+1)*(m : ℝ) := by
    have h := (div_lt_iff₀ hpow).mp hsize
    simpa only [mul_comm] using h
  have htail : (c : ℝ)*(m : ℝ)^r*Real.exp (-(ε : ℝ)^2*(m : ℝ)/2) < 1/8 := by
    have hexp : -(ε : ℝ)^2*(m : ℝ)/2 = -(a*(m : ℝ)) := by dsimp [a]; ring
    rw [hexp, mul_assoc]
    apply (mul_le_mul_of_nonneg_left (polynomial_exp_tail r ha hmpos)
      (Nat.cast_nonneg c)).trans_lt
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ (mul_pos hpow hmpos)).mpr
    have hcf : 0 < ((r+1).factorial : ℝ) := hfac
    nlinarith only [hlarge,hcf]
  let K : ℕ := c*m^r
  have hK : (K : ℝ) = (c : ℝ)*(m : ℝ)^r := by simp only [K,Nat.cast_mul,Nat.cast_pow]
  let δ : ℝ := 1/(8*((K : ℝ)+1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hsmall : (K : ℝ)*δ < 1/8 := by
    dsimp [δ]
    rw [← mul_div_assoc, mul_one]
    apply (div_lt_iff₀ (by positivity : (0 : ℝ) < 8*((K : ℝ)+1))).mpr
    linarith
  refine ⟨δ,hδ,8*(m^2+K*b)+1,?_⟩
  intro n hn
  have hn' : 8*((m : ℝ)^2+(K : ℝ)*b)+1 ≤ n := by exact_mod_cast hn
  have hnpos' : 0 < n := by
    have : 0 < 8*(m^2+K*b)+1 := by omega
    omega
  have hnposR : (0 : ℝ) < n := Nat.cast_pos.mpr hnpos'
  have hcollision : ((m : ℝ)^2+(K : ℝ)*b)/n < 1/8 := by
    apply (div_lt_iff₀ hnposR).mpr
    linarith only [hn']
  refine ⟨hnpos',hcond.le,?_⟩
  rw [← hK] at htail ⊢
  have heq : (m : ℝ)^2/n + (K : ℝ)*(δ+(b : ℝ)/n+Real.exp (-(ε : ℝ)^2*(m : ℝ)/2)) =
      ((m : ℝ)^2+(K : ℝ)*b)/n + (K : ℝ)*δ +
        (K : ℝ)*Real.exp (-(ε : ℝ)^2*(m : ℝ)/2) := by ring
  rw [heq]
  linarith only [hcollision,hsmall,htail]


end SingletonTransfer.SamplingBounds
