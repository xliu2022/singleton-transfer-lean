module

public import SingletonTransfer.Regularity.HostHierarchyConstructionBase
public import SingletonTransfer.Regularity.HostHierarchyConstructionStep

/-!
# The unconditional actual host hierarchy construction in every rank

The actual rank-two base and actual successor construction discharge the
entire induction. All full-vector regularity, balance, source editing,
class refinement and parameter-order requirements are those of the
displayed construction proposition; no repair or stopping hypothesis
remains in this theorem.
-/

@[expose] public section

namespace SingletonTransfer.Regularity

universe u

/-- Actual host hierarchy constructions exist through every rank at least
two, with arbitrary positive original class count and full-vector requests. -/
theorem hostHierarchyConstruction_allRanks (r : ℕ) (hr : 1 ≤ r) :
    HostHierarchyConstruction.{u} r := by
  have h : ∀ n : ℕ, HostHierarchyConstruction.{u} (n + 1) := by
    intro n
    induction n with
    | zero => exact hostHierarchyConstruction_one
    | succ n ih => exact hostHierarchyConstruction_succ ih
  simpa only [Nat.sub_add_cancel hr] using h (r - 1)

end SingletonTransfer.Regularity
