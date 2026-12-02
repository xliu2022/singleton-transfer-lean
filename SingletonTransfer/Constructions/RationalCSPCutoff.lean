module

public import SingletonTransfer.Constructions.RationalCSPParameters
public import SingletonTransfer.Constructions.CSPTestabilityCutoff

/-! # Executable finite host cutoffs for the rational CSP schedules -/

@[expose] public section

namespace SingletonTransfer.FiniteCSP

def rationalCollisionCutoff (J : ℕ) (α r : ℚ) : ℕ :=
  max (J + 1) (⌊2 * (J : ℚ) ^ 2 / (α * r)⌋₊ + 1)

theorem rationalCollisionCutoff_spec (J : ℕ) {α r : ℚ} (hα : 0 < α) (hr : 0 < r) :
    0 < rationalCollisionCutoff J α r ∧ J ≤ rationalCollisionCutoff J α r ∧
      ∀ n : ℕ, rationalCollisionCutoff J α r ≤ n →
        (J : ℝ)^2 * (1 / ((α : ℝ)*n)) < (r : ℝ)/2 := by
  have hJ : J < rationalCollisionCutoff J α r :=
    (Nat.lt_succ_self J).trans_le (le_max_left _ _)
  refine ⟨(Nat.zero_le J).trans_lt hJ, hJ.le, ?_⟩
  intro n hn
  have hαR : (0 : ℝ) < α := Rat.cast_pos.mpr hα
  have hrR : (0 : ℝ) < r := Rat.cast_pos.mpr hr
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr
    ((Nat.zero_le J).trans_lt (hJ.trans_le hn))
  have hf := Nat.lt_floor_add_one (2 * (J : ℚ)^2 / (α*r))
  have hquotQ : 2 * (J : ℚ)^2 / (α*r) < n := hf.trans_le
    (by exact_mod_cast (le_max_right (J+1) _).trans hn)
  have hquot : 2 * (J : ℝ)^2 / ((α : ℝ)*(r : ℝ)) < n := by
    exact_mod_cast hquotQ
  have hmul := (div_lt_iff₀ (mul_pos hαR hrR)).mp hquot
  rw [mul_one_div]
  apply (div_lt_iff₀ (mul_pos hαR hnR)).mpr
  nlinarith only [hmul]

namespace RationalTestabilityParameters

variable {k q : ℕ} {ε : ℚ}

def fineFloor (P : RationalTestabilityParameters k q ε) (U t : ℕ) : ℚ :=
  P.κ t / (8*((U : ℚ)+1))

theorem fineFloor_pos (P : RationalTestabilityParameters k q ε) (U t : ℕ) :
    0 < P.fineFloor U t := div_pos (P.κ_pos t) (by positivity)

theorem fineFloor_cast (P : RationalTestabilityParameters k q ε) (U t : ℕ) :
    (P.fineFloor U t : ℝ) = P.toReal.fineFloor U t := by
  simp only [fineFloor, TestabilityParameters.fineFloor, toReal, Rat.cast_div,
    Rat.cast_mul, Rat.cast_add, Rat.cast_natCast, Rat.cast_one, Rat.cast_ofNat]

def uniformCutoff (P : RationalTestabilityParameters k q ε) (U : ℕ) : ℕ :=
  max P.initialSize ((Finset.univ.sup fun i : Fin (U+1) =>
    rationalCollisionCutoff (liftVertexBound k q i.val)
      (P.fineFloor U i.val) (P.τ ^ liftClauseBound k q i.val)) + 1)

theorem uniformCutoff_spec (P : RationalTestabilityParameters k q ε) (U : ℕ) :
    P.initialSize ≤ P.uniformCutoff U ∧ 0 < P.uniformCutoff U ∧
      ∀ t : ℕ, t ≤ U → liftVertexBound k q t ≤ P.uniformCutoff U ∧
        ∀ n : ℕ, P.uniformCutoff U ≤ n → ∀ m : ℕ, m ≤ liftClauseBound k q t →
          (liftVertexBound k q t : ℝ)^2 * (1 / (P.toReal.fineFloor U t * n)) <
            P.toReal.τ ^ m - (m : ℝ)*P.toReal.δ t := by
  have hsize : P.initialSize ≤ P.uniformCutoff U := le_max_left _ _
  refine ⟨hsize, P.initialSize_pos.trans_le hsize, ?_⟩
  intro t ht
  let i : Fin (U+1) := ⟨t, by omega⟩
  let N := rationalCollisionCutoff (liftVertexBound k q t)
    (P.fineFloor U t) (P.τ ^ liftClauseBound k q t)
  have hNM : N ≤ P.uniformCutoff U :=
    (Finset.le_sup (f := fun i : Fin (U+1) =>
      rationalCollisionCutoff (liftVertexBound k q i.val)
        (P.fineFloor U i.val) (P.τ ^ liftClauseBound k q i.val))
      (Finset.mem_univ i)).trans ((Nat.le_succ _).trans (le_max_right _ _))
  obtain ⟨_, hNJ, hN⟩ := rationalCollisionCutoff_spec (liftVertexBound k q t)
    (P.fineFloor_pos U t) (pow_pos P.τ_pos _)
  refine ⟨hNJ.trans hNM, ?_⟩
  intro n hn m hm
  have hsmall := hN n (hNM.trans hn)
  rw [P.fineFloor_cast, Rat.cast_pow] at hsmall
  exact hsmall.trans_le (P.toReal.counting_margin t m hm)

end RationalTestabilityParameters
end SingletonTransfer.FiniteCSP
