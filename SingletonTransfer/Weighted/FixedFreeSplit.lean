module

public import SingletonTransfer.Weighted.FixedProductWeight
public import SingletonTransfer.Hypergraph.OneFreeCoordinate

/-! # Exposing a free coordinate while retaining a different prescribed one -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.WeightedKernel

open scoped BigOperators
open TestSystem

universe u v

attribute [local instance] Classical.propDecidable

variable {I : Type u} {X : Type v} [Fintype I] [DecidableEq I]
  [Fintype X] [DecidableEq X]

theorem mean_fixedWeight_split_free (μ : X → ℝ) (i f : I) (hif : i ≠ f)
    (a : X) (g : (I → X) → ℝ) :
    mean (fixedWeight μ i a) g =
      mean (fixedWeight μ (⟨i, hif⟩ : {j : I // j ≠ f}) a)
        (fun b => mean μ (fun x => g ((Equiv.piSplitAt f (fun _ : I => X)).symm (x, b)))) := by
  rw [fixedWeight_eq_piWeight, mean_pi_split _ _ f]
  have hf : fixedFactors μ i a f = μ := by
    simp only [fixedFactors, Ne.symm hif, ite_false]
  have hrest : (fun j : {j : I // j ≠ f} => fixedFactors μ i a j.val) =
      fixedFactors μ (⟨i, hif⟩ : {j : I // j ≠ f}) a := by
    funext j x
    have he : j = ⟨i, hif⟩ ↔ j.val = i := Subtype.ext_iff
    simp only [fixedFactors, he]
  rw [hf, hrest, ← fixedWeight_eq_piWeight, mean_swap]

omit [DecidableEq I] [Fintype I] [Fintype X] [DecidableEq X] in
theorem piSplitAt_fin_eq_completeTuple {k : ℕ} (f : Fin k)
    (b : OtherPositions f → X) (x : X) :
    (Equiv.piSplitAt f (fun _ : Fin k => X)).symm (x, b) = completeTuple f b x := by
  funext j
  by_cases hj : j = f
  · subst j
    simp only [Equiv.piSplitAt_symm_apply, dite_true, completeTuple_free]
  · simp only [Equiv.piSplitAt_symm_apply, hj, dite_false, completeTuple]

end SingletonTransfer.WeightedKernel
