module

public import SingletonTransfer.Constructions.CSPClauseSupports
public import SingletonTransfer.Constructions.CSPLinearSatisfiability

/-! Exact finite clause bounds and zero-violation assignments. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.FiniteCSP

open scoped BigOperators

universe u v
attribute [local instance] Classical.propDecidable
variable {k : ℕ} {J : Type u} [Fintype J] {L : Type v} [Fintype L]

/-- Actual clauses form a subset of all assignment/variable-tuple pairs. -/
theorem actualClause_card_le (D : System k J L) :
    Fintype.card (ActualClause D) ≤ Fintype.card L ^ k * Fintype.card J ^ k := by
  simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] using
    Fintype.card_le_of_injective (fun c : ActualClause D => c.val) Subtype.val_injective

/-- The uniform linear lift has a clause bound independent of its template. -/
theorem actualClause_linearLift_card_le {t q : ℕ} (D : System k (Fin t) (Fin q)) :
    Fintype.card (ActualClause (linearLift D)) ≤ q ^ k * (t * liftOrder k t q) ^ k := by
  simpa only [Fintype.card_prod, Fintype.card_fin] using actualClause_card_le (linearLift D)

omit [Fintype J] in
/-- A genuinely satisfying assignment violates exactly zero actual clauses. -/
theorem System.Satisfies.violationCount_eq_zero {D : System k J L} {σ : J → L}
    (hσ : D.Satisfies σ) : D.violationCount σ = 0 := by
  have h := (D.satisfies_iff_no_violations σ).mp hσ
  simp only [System.violationCount, h, Finset.card_empty, Finset.sum_const_zero]

end SingletonTransfer.FiniteCSP
