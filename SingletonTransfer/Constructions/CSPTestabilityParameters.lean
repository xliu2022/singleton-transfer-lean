module

public import SingletonTransfer.Constructions.CSPTagBlocks
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! A noncircular scalar schedule for actual finite CSP testability. -/

@[expose] public section

namespace SingletonTransfer.FiniteCSP

def liftVertexBound (k q t : ℕ) : ℕ := t * liftOrder k t q

def liftClauseBound (k q t : ℕ) : ℕ := q ^ k * liftVertexBound k q t ^ k

/-- Coarse constants are fixed first; regularity precision depends only
on the coarse size. The fine size enters only the later host cutoff. -/
structure TestabilityParameters (k q : ℕ) (ε : ℝ) where
  initialSize : ℕ
  initialSize_pos : 0 < initialSize
  τ : ℝ
  β : ℝ
  η : ℝ
  τ_pos : 0 < τ
  τ_le_one : τ ≤ 1
  β_pos : 0 < β
  η_pos : 0 < η
  κ : ℕ → ℝ
  δ : ℕ → ℝ
  κ_pos : ∀ t, 0 < κ t
  δ_pos : ∀ t, 0 < δ t
  error_budget : ∀ t : ℕ,
    (q : ℝ)^k * ((k : ℝ)^2 * (2 / initialSize) + (k : ℝ)*t*κ t + τ) + β ≤ ε
  active_budget : ∀ t : ℕ, (t : ℝ) * κ t < 1
  density_budget : (q : ℝ)^k * η / β ≤ 1/8
  regularity_budget : ∀ t, (q : ℝ)^k * δ t / (κ t)^k ≤ 1/8
  counting_budget : ∀ t,
    δ t ≤ τ ^ liftClauseBound k q t / (4 * ((liftClauseBound k q t : ℝ)+1))

theorem exists_testabilityParameters (k q : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Nonempty (TestabilityParameters k q ε) := by
  let C : ℝ := (q : ℝ)^k
  let K : ℝ := k
  have hC : 0 ≤ C := pow_nonneg (Nat.cast_nonneg _) _
  have hK : 0 ≤ K := Nat.cast_nonneg _
  have hC1 : 0 < C+1 := by positivity
  have hK1 : 0 < K+1 := by positivity
  let b : ℝ := min (1/2) (ε / (4*(C+1)*(K+1)^2))
  have hb : 0 < b := lt_min (by norm_num) (div_pos hε (by positivity))
  have hbhalf : b ≤ 1/2 := min_le_left _ _
  have hbeps : 4*(C+1)*(K+1)^2*b ≤ ε := by
    have hbound : b ≤ ε / (4*(C+1)*(K+1)^2) := min_le_right _ _
    have h := (le_div_iff₀ (show 0 < 4*(C+1)*(K+1)^2 by positivity)).mp hbound
    nlinarith only [h]
  obtain ⟨q₀,hq₀⟩ := exists_nat_gt (max 1 (2/b))
  have hq₀R : (0 : ℝ) < q₀ := lt_trans zero_lt_one ((le_max_left _ _).trans_lt hq₀)
  have hcap : (2 : ℝ)/q₀ ≤ b := by
    apply (div_le_iff₀ hq₀R).mpr
    have h := (div_lt_iff₀ hb).mp ((le_max_right _ _).trans_lt hq₀)
    nlinarith only [h]
  let κ : ℕ → ℝ := fun t => b / ((K+1)*((t : ℝ)+1))
  have hκ : ∀ t, 0 < κ t := fun t => div_pos hb (by positivity)
  have hκeq (t : ℕ) : κ t * ((K+1)*((t : ℝ)+1)) = b := by
    exact div_mul_cancel₀ b (ne_of_gt (by positivity))
  have hκt (t : ℕ) : (t : ℝ)*κ t ≤ b := by
    have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    have hden : (t : ℝ) ≤ (K+1)*((t : ℝ)+1) := by
      nlinarith only [hK, ht, mul_nonneg hK ht]
    have h := mul_le_mul_of_nonneg_right hden (hκ t).le
    rw [mul_comm ((K+1)*((t : ℝ)+1)), hκeq] at h
    exact h
  have hκKt (t : ℕ) : K*(t : ℝ)*κ t ≤ b := by
    have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    have hden : K*(t : ℝ) ≤ (K+1)*((t : ℝ)+1) := by
      nlinarith only [hK, ht]
    have h := mul_le_mul_of_nonneg_right hden (hκ t).le
    rw [mul_comm ((K+1)*((t : ℝ)+1)), hκeq] at h
    exact h
  let δ : ℕ → ℝ := fun t => min ((κ t)^k / (16*(C+1)))
    (b ^ liftClauseBound k q t / (8*((liftClauseBound k q t : ℝ)+1)))
  have hδ : ∀ t, 0 < δ t := by
    intro t
    exact lt_min (div_pos (pow_pos (hκ t) _) (by positivity))
      (div_pos (pow_pos hb _) (by positivity))
  let η : ℝ := b / (16*(C+1))
  have hη : 0 < η := div_pos hb (by positivity)
  have hηeq : η * (16*(C+1)) = b := div_mul_cancel₀ b (by positivity)
  refine ⟨{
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
  }⟩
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
      (by positivity) (by nlinarith only [(show (0 : ℝ) ≤ liftClauseBound k q t from Nat.cast_nonneg _)]))

end SingletonTransfer.FiniteCSP
