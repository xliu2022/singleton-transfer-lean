module

public import SingletonTransfer.Constructions.CSPTestability
public import SingletonTransfer.Constructions.RationalCSPCutoff
public import SingletonTransfer.Regularity.RationalUnaryRegularityBound

/-!
# An executable one-sided finite-domain satisfiability bound

The cutoff uses rational arithmetic, finite maxima and explicit integer
energy recurrences. Its correctness is proved against the actual clause
system on every finite host; no testing or regularity premise remains.
-/

@[expose] public section

namespace SingletonTransfer.FiniteCSP

open scoped BigOperators
open Regularity Regularity.UnaryPartition WeightedKernel Reduced.Sampling

universe u

def effectiveCSPRegularityBound (k q : ℕ) {ε : ℚ} (hε : 0 < ε) : ℕ :=
  let p := rationalTestabilityParameters k q hε
  rationalUnaryRegularityBound k (q^k) p.initialSize p.δ (p.η^2)

def effectiveCSPTestabilityBound (k q : ℕ) {ε : ℚ} (hε : 0 < ε) : ℕ :=
  (rationalTestabilityParameters k q hε).uniformCutoff
    (effectiveCSPRegularityBound k q hε)

/-- The executable cutoff is fixed before every finite host and its clauses. -/
theorem effectiveCSPTestabilityBound_spec (k q : ℕ) (hk : 0 < k) (hq : 0 < q)
    {ε : ℚ} (hε : 0 < ε) :
    0 < effectiveCSPTestabilityBound k q hε ∧
      ∀ (V : Type u) [Fintype V] (H : System k V (Fin q)),
        H.LocallySatisfiable (effectiveCSPTestabilityBound k q hε) →
          ∃ σ : V → Fin q,
            (H.violationCount σ : ℝ) ≤ (ε : ℝ) * (Fintype.card V : ℝ)^k := by
  classical
  let pQ := rationalTestabilityParameters k q hε
  let p := pQ.toReal
  let U := effectiveCSPRegularityBound k q hε
  let M := effectiveCSPTestabilityBound k q hε
  obtain ⟨hMsize, hMpos, hcut⟩ := pQ.uniformCutoff_spec U
  refine ⟨hMpos, ?_⟩
  intro V _ H hlocal
  by_cases hn : M ≤ Fintype.card V
  · let : Nonempty V := Fintype.card_pos_iff.mp (hMpos.trans_le hn)
    obtain ⟨P₀, hP₀size, hP₀cap⟩ := exists_equitable_mass_cap (X := V)
      p.initialSize_pos (hMsize.trans hn)
    obtain ⟨P, Q, hP, hQP, hbad, hPbound, hQbound, hgap⟩ :=
      UnaryPartition.rationalUnaryRegularityBound_spec k (q^k) pQ.initialSize
        pQ.δ pQ.δ_pos (pow_pos pQ.η_pos 2) V (Fin k → Fin q)
        (by simp only [Fintype.card_fun, Fintype.card_fin, le_refl]) P₀ hP₀size.le H.relations
    rw [Rat.cast_pow] at hgap
    change P.size ≤ U at hPbound
    change Q.size ≤ U at hQbound
    have hselect : (Fintype.card (Fin k → Fin q) : ℝ) * p.η / p.β +
        (Fintype.card (Fin k → Fin q) : ℝ) * p.δ P.size /
          (p.κ P.size)^Fintype.card (Fin k) +
        (Q.size : ℝ) * p.fineFloor U P.size / p.κ P.size < 1 := by
      simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
      have h₁ := p.density_budget
      have h₂ := p.regularity_budget P.size
      have h₃ := p.fineFloor_budget hQbound P.size
      linarith only [h₁, h₂, h₃]
    obtain ⟨b, hlarge, hreg, herror⟩ := P.exists_selected_profiles Q hQP H.relations
      (p.κ_pos P.size) (p.active_budget P.size) (p.fineFloor_pos U P.size).le
      p.β_pos p.η_pos.le hgap (fun ℓ => (hbad ℓ).le) hselect
    have hm := actualClause_linearLift_card_le (supportTemplate H P Q
      (p.κ P.size) p.τ b)
    have hcount := (hcut P.size hPbound).2 (Fintype.card V) hn
      (Fintype.card (ActualClause (linearLift
        (supportTemplate H P Q (p.κ P.size) p.τ b))))
      (by simpa only [liftClauseBound, liftVertexBound] using hm)
    obtain ⟨σ, hσ⟩ := supportTemplate_satisfiable hk hq H P Q b
      p.τ_pos.le p.τ_le_one (p.fineFloor_pos U P.size) (p.δ_pos P.size).le
      hlarge hreg hlocal (hcut P.size hPbound).1 hcount
    have hB : (0 : ℝ) ≤ 2 / p.initialSize :=
      div_nonneg (by norm_num) (Nat.cast_nonneg _)
    have hcap : ∀ a, P.labelMass a ≤ 2 / p.initialSize :=
      hP.labelMass_le_of_cap hB hP₀cap
    refine ⟨σ ∘ P.label, violationCount_le_of_cap H P Q (p.κ_pos P.size).le
      p.τ_pos.le hB hcap b σ hσ herror.le ?_⟩
    simpa only [Fintype.card_fin] using p.error_budget P.size
  · obtain ⟨σ, hσ⟩ := hlocal.satisfiable (Nat.le_of_lt (lt_of_not_ge hn))
    refine ⟨σ, ?_⟩
    rw [hσ.violationCount_eq_zero, Nat.cast_zero]
    exact mul_nonneg (Rat.cast_nonneg.mpr hε.le) (pow_nonneg (Nat.cast_nonneg _) k)

end SingletonTransfer.FiniteCSP
