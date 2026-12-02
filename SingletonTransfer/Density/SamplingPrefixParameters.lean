module

public import SingletonTransfer.Density.SamplingPrefixBounds

/-! A finite sample size, a positive bad-prefix allowance, and a host cutoff in that order. -/

@[expose] public section

namespace SingletonTransfer.SamplingBounds

theorem eventually_small_prefix_failure (r c b : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m → ∃ δ : ℝ, 0 < δ ∧
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 0 < n ∧
        4*((r : ℝ)+1)/ε ≤ m ∧
        (m : ℝ)^2/n + (c : ℝ)*(m : ℝ)^r*
          (δ+(b : ℝ)/n+Real.exp (-ε^2*(m : ℝ)/2)) < 1 := by
  let a : ℝ := ε^2/2
  have ha : 0 < a := by dsimp [a]; positivity
  have hpow : 0 < a^(r+1) := pow_pos ha _
  have hfac : (0 : ℝ) < (r+1).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  obtain ⟨M,hM⟩ := exists_nat_gt
    (max (4*((r : ℝ)+1)/ε) (8*((c : ℝ)+1)*(r+1).factorial/a^(r+1)))
  refine ⟨M,?_⟩
  intro m hm
  have hMm : (M : ℝ) ≤ m := by exact_mod_cast hm
  have hcond : 4*((r : ℝ)+1)/ε < m :=
    (lt_of_le_of_lt (le_max_left _ _) hM).trans_le hMm
  have hsize : 8*((c : ℝ)+1)*(r+1).factorial/a^(r+1) < m :=
    (lt_of_le_of_lt (le_max_right _ _) hM).trans_le hMm
  have hmpos : (0 : ℝ) < m := (div_pos (by positivity) hε).trans hcond
  have hlarge : 8*((c : ℝ)+1)*(r+1).factorial < a^(r+1)*(m : ℝ) := by
    have h := (div_lt_iff₀ hpow).mp hsize
    simpa only [mul_comm] using h
  have htail : (c : ℝ)*(m : ℝ)^r*Real.exp (-ε^2*(m : ℝ)/2) < 1/8 := by
    have hexp : -ε^2*(m : ℝ)/2 = -(a*(m : ℝ)) := by dsimp [a]; ring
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
  have heq : (m : ℝ)^2/n + (K : ℝ)*(δ+(b : ℝ)/n+Real.exp (-ε^2*(m : ℝ)/2)) =
      ((m : ℝ)^2+(K : ℝ)*b)/n + (K : ℝ)*δ +
        (K : ℝ)*Real.exp (-ε^2*(m : ℝ)/2) := by ring
  rw [heq]
  linarith only [hcollision,hsmall,htail]

end SingletonTransfer.SamplingBounds
