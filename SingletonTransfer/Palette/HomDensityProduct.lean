module

public import SingletonTransfer.Palette.CopyCounts
public import SingletonTransfer.Weighted.FreshObservationCount

/-! Actual homomorphism density as the product of its ordered tuple tests. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Palette

open WeightedKernel
open scoped BigOperators

universe u v
attribute [local instance] Classical.propDecidable
variable {k : ℕ} {I : Type u} {V : Type v} [Fintype I] [Fintype V]

def tuplePositions (A : Palette k I) (hA : A.Rainbow) (e : A.tuples) : Fin k ↪ I :=
  ⟨e.val, hA e.val e.property⟩

theorem indicator_homFunctions_eq_product (A : Palette k I) (P : Palette k V)
    (f : I → V) :
    indicator (homFunctions A P) f = ∏ e : A.tuples, indicator P.tuples (f ∘ e.val) := by
  classical
  by_cases hf : f ∈ homFunctions A P
  · rw [indicator, ite_eq_left hf]
    symm
    apply Finset.prod_eq_one
    intro e _
    exact ite_eq_left (mem_homFunctions.mp hf e.val e.property)
  · rw [indicator, ite_eq_right hf]
    have hex : ∃ e : A.tuples, f ∘ e.val ∉ P.tuples := by
      by_contra h
      apply hf
      apply mem_homFunctions.mpr
      intro t ht
      exact not_not.mp (fun hn => h ⟨⟨t,ht⟩,hn⟩)
    obtain ⟨e, he⟩ := hex
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ e)
    exact ite_eq_right he

theorem homDensity_eq_reusedObservationCount (A : Palette k I) (hA : A.Rainbow)
    (P : Palette k V) (μ : V → ℝ) :
    homDensity A P μ = reusedObservationCount (tuplePositions A hA)
      (fun _ => indicator P.tuples) (fun _ => μ) := by
  classical
  rw [homDensity_eq_mean]
  apply congrArg (mean (piWeight (fun _ : I => μ)))
  funext f
  exact indicator_homFunctions_eq_product A P f

end SingletonTransfer.Palette
