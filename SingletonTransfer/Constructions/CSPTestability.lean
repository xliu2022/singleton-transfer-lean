module

public import SingletonTransfer.Constructions.CSPTemplateViolations
public import SingletonTransfer.Constructions.CSPFiniteBounds
public import SingletonTransfer.Constructions.CSPTestabilityCutoff
public import SingletonTransfer.Regularity.UnaryProductRegularity

/-!
# One-sided finite-domain satisfiability testability

The local cutoff precedes the finite host and all of its clauses. Every
small induced instance being satisfiable forces an actual global label
assignment with few actual forbidden clauses. The proof constructs two
common unary partitions, selects actual large regular fine cells, embeds
a finite linear satisfiability lift, and counts the original host errors.
No satisfiability-testing or removal oracle is assumed.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.FiniteCSP

open scoped BigOperators
open Regularity Regularity.UnaryPartition WeightedKernel Reduced.Sampling

universe u
attribute [local instance] Classical.propDecidable

/-- Actual one-sided testability for fixed positive arity and finite domain.
All source vertices, including isolated ones, remain part of the instance. -/
theorem exists_local_satisfiability_bound (k q : ℕ) (hk : 0 < k) (hq : 0 < q)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, 0 < M ∧ ∀ (V : Type u) [Fintype V] (H : System k V (Fin q)),
      H.LocallySatisfiable M → ∃ σ : V → Fin q,
        (H.violationCount σ : ℝ) ≤ ε * (Fintype.card V : ℝ)^k := by
  obtain ⟨p⟩ := exists_testabilityParameters k q hε
  obtain ⟨U, _hU, hregular⟩ := exists_two_scale_regularity_bound.{u,0}
    k (q^k) p.initialSize p.δ p.δ_pos (pow_pos p.η_pos 2)
  obtain ⟨M, hMsize, hMpos, hcut⟩ := p.exists_uniform_cutoff U
  refine ⟨M, hMpos, ?_⟩
  intro V _ H hlocal
  by_cases hn : M ≤ Fintype.card V
  · let : Nonempty V := Fintype.card_pos_iff.mp (hMpos.trans_le hn)
    obtain ⟨P₀, hP₀size, hP₀cap⟩ := exists_equitable_mass_cap (X := V)
      p.initialSize_pos (hMsize.trans hn)
    obtain ⟨P, Q, hP, hQP, hbad, hPbound, hQbound, hgap⟩ :=
      hregular V (Fin k → Fin q) (by simp only [Fintype.card_fun, Fintype.card_fin, le_refl])
        P₀ hP₀size.le H.relations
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
    exact mul_nonneg hε.le (pow_nonneg (Nat.cast_nonneg _) k)

end SingletonTransfer.FiniteCSP
