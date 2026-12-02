module

public import SingletonTransfer.Density.PartiteNetwork
public import Mathlib.Topology.Algebra.Polynomial

/-!
# Finite closed repair choices for weighted partite networks

For a fixed finite relation network, its copy probability and every possible
subnetwork deletion cost are ordinary finite polynomials in the weights.
The existence of a copy-free subnetwork within a fixed cost is therefore
a finite union of closed conditions.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.WeightedPartite

open scoped BigOperators
open Regularity WeightedKernel

universe u v
attribute [local instance] Classical.propDecidable

variable {k : ℕ} {I : Type u} [Fintype I] [DecidableEq I]
  {X : Type v} [Fintype X] [DecidableEq X]

/-- Actual full-copy probability varies continuously with all base weights. -/
theorem continuous_copyDensity (F : KGraph k I) (R : Network k I X) :
    Continuous (copyDensity F R) := by
  unfold copyDensity mass piWeight
  fun_prop

omit [DecidableEq I] [Fintype X] in
/-- Every fixed actual subnetwork has a polynomial deletion cost. -/
theorem continuous_editCost (R S : Network k I X) : Continuous (editCost R S) := by
  unfold editCost mass piWeight
  fun_prop

/-- Existence of an actual copy-free subnetwork with the required total cost. -/
def Repairable (F : KGraph k I) (R : Network k I X) (a : ℝ) (μ : X → ℝ) : Prop :=
  ∃ S : Network k I X, (∀ e, S e ⊆ R e) ∧ copies F S = ∅ ∧ editCost R S μ ≤ a

/-- There are only finitely many actual editing choices; no compactness
hypothesis on the size of the colour set is used. -/
theorem isClosed_repairable (F : KGraph k I) (R : Network k I X) (a : ℝ) :
    IsClosed {μ : X → ℝ | Repairable F R a μ} := by
  simp only [Repairable, Set.ofPred_exists]
  apply isClosed_iUnion_of_finite
  intro S
  by_cases hs : ∀ e, S e ⊆ R e
  · by_cases hf : copies F S = ∅
    · simpa only [hs, hf, implies_true, true_and] using
        isClosed_le (continuous_editCost R S) (continuous_const : Continuous (fun _ : X → ℝ => a))
    · simp only [hs, hf, false_and, and_false, Set.ofPred_false, isClosed_empty]
  · simp only [hs, false_and, Set.ofPred_false, isClosed_empty]

end SingletonTransfer.WeightedPartite
