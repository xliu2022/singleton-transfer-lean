module

public import SingletonTransfer.Constructions.CSPLinearLift

/-! # Explicit membership in the actual tagged row family -/

@[expose] public section

namespace SingletonTransfer.FiniteCSP

theorem mem_rowsForClause {k t q : ℕ} (c : PotentialClause k t q)
    (r : Fin (t + 1) → Fin (liftOrder k t q)) :
    r ∈ rowsForClause c ↔ r ∈ liftRows k t q ∧ r (Fin.last t) ∈ tagBlock c := by
  classical
  exact Finset.mem_filter

end SingletonTransfer.FiniteCSP
