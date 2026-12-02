module

public import SingletonTransfer.Constructions.CSPTestabilityParameters
public import Mathlib.Data.Rat.Floor

/-!
# Rational, executable parameters for finite CSP testability

All numeric data are rational arithmetic and integer powers. The only
rounding operation is the computable natural floor of a rational number.
The accompanying real-valued record is used only by mathematical proofs.
-/

@[expose] public section

namespace SingletonTransfer.FiniteCSP

structure RationalTestabilityParameters (k q : ℕ) (ε : ℚ) where
  initialSize : ℕ
  initialSize_pos : 0 < initialSize
  τ : ℚ
  β : ℚ
  η : ℚ
  τ_pos : 0 < τ
  τ_le_one : τ ≤ 1
  β_pos : 0 < β
  η_pos : 0 < η
  κ : ℕ → ℚ
  δ : ℕ → ℚ
  κ_pos : ∀ t, 0 < κ t
  δ_pos : ∀ t, 0 < δ t
  error_budget : ∀ t : ℕ,
    (q : ℚ)^k * ((k : ℚ)^2 * (2 / initialSize) + (k : ℚ)*t*κ t + τ) + β ≤ ε
  active_budget : ∀ t : ℕ, (t : ℚ) * κ t < 1
  density_budget : (q : ℚ)^k * η / β ≤ 1/8
  regularity_budget : ∀ t, (q : ℚ)^k * δ t / (κ t)^k ≤ 1/8
  counting_budget : ∀ t,
    δ t ≤ τ ^ liftClauseBound k q t / (4 * ((liftClauseBound k q t : ℚ)+1))

def rationalTestabilityParameters (k q : ℕ) {ε : ℚ} (hε : 0 < ε) :
    RationalTestabilityParameters k q ε := by
  let C : ℚ := (q : ℚ)^k
  let K : ℚ := k
  have hC : 0 ≤ C := pow_nonneg (Nat.cast_nonneg _) _
  have hK : 0 ≤ K := Nat.cast_nonneg _
  have hC1 : 0 < C+1 := by positivity
  have hK1 : 0 < K+1 := by positivity
  let b : ℚ := min (1/2) (ε / (4*(C+1)*(K+1)^2))
  have hb : 0 < b := lt_min (by norm_num) (div_pos hε (by positivity))
  have hbhalf : b ≤ 1/2 := min_le_left _ _
  have hbeps : 4*(C+1)*(K+1)^2*b ≤ ε := by
    have hbound : b ≤ ε / (4*(C+1)*(K+1)^2) := min_le_right _ _
    have h := (le_div_iff₀ (show 0 < 4*(C+1)*(K+1)^2 by positivity)).mp hbound
    nlinarith only [h]
  let q₀ : ℕ := ⌊2 / b⌋₊ + 2
  have hq₀R : (0 : ℚ) < q₀ := Nat.cast_pos.mpr (by dsimp only [q₀]; omega)
  have hquot : 2 / b < (q₀ : ℚ) := by
    have hf := Nat.lt_floor_add_one (2 / b)
    dsimp only [q₀]
    push_cast
    linarith only [hf]
  have hcap : (2 : ℚ)/q₀ ≤ b := by
    apply (div_le_iff₀ hq₀R).mpr
    have h := (div_lt_iff₀ hb).mp hquot
    nlinarith only [h]
  let κ : ℕ → ℚ := fun t => b / ((K+1)*((t : ℚ)+1))
  have hκ : ∀ t, 0 < κ t := fun t => div_pos hb (by positivity)
  have hκeq (t : ℕ) : κ t * ((K+1)*((t : ℚ)+1)) = b := by
    exact div_mul_cancel₀ b (ne_of_gt (by positivity))
  have hκt (t : ℕ) : (t : ℚ)*κ t ≤ b := by
    have ht : (0 : ℚ) ≤ t := Nat.cast_nonneg t
    have hden : (t : ℚ) ≤ (K+1)*((t : ℚ)+1) := by
      nlinarith only [hK, ht, mul_nonneg hK ht]
    have h := mul_le_mul_of_nonneg_right hden (hκ t).le
    rw [mul_comm ((K+1)*((t : ℚ)+1)), hκeq] at h
    exact h
  have hκKt (t : ℕ) : K*(t : ℚ)*κ t ≤ b := by
    have ht : (0 : ℚ) ≤ t := Nat.cast_nonneg t
    have hden : K*(t : ℚ) ≤ (K+1)*((t : ℚ)+1) := by
      nlinarith only [hK, ht]
    have h := mul_le_mul_of_nonneg_right hden (hκ t).le
    rw [mul_comm ((K+1)*((t : ℚ)+1)), hκeq] at h
    exact h
  let δ : ℕ → ℚ := fun t => min ((κ t)^k / (16*(C+1)))
    (b ^ liftClauseBound k q t / (8*((liftClauseBound k q t : ℚ)+1)))
  have hδ : ∀ t, 0 < δ t := by
    intro t
    exact lt_min (div_pos (pow_pos (hκ t) _) (by positivity))
      (div_pos (pow_pos hb _) (by positivity))
  let η : ℚ := b / (16*(C+1))
  have hη : 0 < η := div_pos hb (by positivity)
  have hηeq : η * (16*(C+1)) = b := div_mul_cancel₀ b (by positivity)
  refine {
    initialSize := q₀
    initialSize_pos := Nat.cast_pos.mp hq₀R
    τ := b
    β := b
    η := η
    τ_pos := hb
    τ_le_one := hbhalf.trans (by norm_num)
    β_pos := hb
    η_pos := hη
    κ := κ
    δ := δ
    κ_pos := hκ
    δ_pos := hδ
    error_budget := ?_
    active_budget := ?_
    density_budget := ?_
    regularity_budget := ?_
    counting_budget := ?_
  }
  · intro t
    change C*(K^2*(2/q₀)+K*t*κ t+b)+b ≤ ε
    have hcap' := mul_le_mul_of_nonneg_left hcap (sq_nonneg K)
    have hsum : K^2*(2/q₀)+K*t*κ t+b ≤ (K^2+2)*b := by
      nlinarith only [hcap', hκKt t]
    have hscale := mul_le_mul_of_nonneg_left hsum hC
    have hfactor : C*(K^2+2)+1 ≤ 4*(C+1)*(K+1)^2 := by
      nlinarith [mul_nonneg hC hK, mul_nonneg hC (sq_nonneg K)]
    have hfinal := mul_le_mul_of_nonneg_right hfactor hb.le
    nlinarith only [hscale, hfinal, hbeps]
  · intro t
    exact (hκt t).trans_lt (hbhalf.trans_lt (by norm_num))
  · change C*η/b ≤ 1/8
    apply (div_le_iff₀ hb).mpr
    nlinarith only [hηeq,hη,hb, mul_nonneg hC hη.le]
  · intro t
    change C*δ t/(κ t)^k ≤ 1/8
    apply (div_le_iff₀ (pow_pos (hκ t) k)).mpr
    have h := (le_div_iff₀ (show 0 < 16*(C+1) by positivity)).mp (min_le_left _ _ : δ t ≤ _)
    change δ t * (16*(C+1)) ≤ (κ t)^k at h
    nlinarith only [h, hδ t, pow_pos (hκ t) k, mul_nonneg hC (hδ t).le]
  · intro t
    exact (min_le_right _ _).trans (div_le_div_of_nonneg_left (pow_nonneg hb.le _)
      (by positivity) (by nlinarith only [(show (0 : ℚ) ≤ liftClauseBound k q t from Nat.cast_nonneg _)]))


namespace RationalTestabilityParameters

variable {k q : ℕ} {ε : ℚ}

noncomputable def toReal (P : RationalTestabilityParameters k q ε) :
    TestabilityParameters k q (ε : ℝ) where
  initialSize := P.initialSize
  initialSize_pos := P.initialSize_pos
  τ := P.τ
  β := P.β
  η := P.η
  τ_pos := Rat.cast_pos.mpr P.τ_pos
  τ_le_one := by exact_mod_cast P.τ_le_one
  β_pos := Rat.cast_pos.mpr P.β_pos
  η_pos := Rat.cast_pos.mpr P.η_pos
  κ := fun t => P.κ t
  δ := fun t => P.δ t
  κ_pos := fun t => Rat.cast_pos.mpr (P.κ_pos t)
  δ_pos := fun t => Rat.cast_pos.mpr (P.δ_pos t)
  error_budget := fun t => by
    have h := (Rat.cast_le (K := ℝ)).mpr (P.error_budget t)
    push_cast at h
    exact h
  active_budget := fun t => by exact_mod_cast P.active_budget t
  density_budget := by
    have h := (Rat.cast_le (K := ℝ)).mpr P.density_budget
    push_cast at h
    exact h
  regularity_budget := fun t => by
    have h := (Rat.cast_le (K := ℝ)).mpr (P.regularity_budget t)
    push_cast at h
    exact h
  counting_budget := fun t => by exact_mod_cast P.counting_budget t

end RationalTestabilityParameters
end SingletonTransfer.FiniteCSP
