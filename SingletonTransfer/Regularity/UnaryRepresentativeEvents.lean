module

public import SingletonTransfer.Regularity.UnaryRepresentativeWeights

/-! Exact relation-event probabilities under independent fibre representatives. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Regularity.UnaryPartition

open scoped BigOperators
open WeightedKernel Reduced.Sampling

universe u v
attribute [local instance] Classical.propDecidable

variable {X : Type u} [Fintype X] [Nonempty X]
  {J : Type v} [Fintype J] [DecidableEq J]

/-- The weighted observation of an injective relation is exactly its ambient
pullback integral; zero-mass fibres require no separate nonemptiness condition. -/
theorem mean_representative_relation (P : UnaryPartition X)
    (T : Finset (J → Fin P.size)) (hT : ∀ a ∈ T, Function.Injective a)
    (g : (J → X) → ℝ) :
    mean (piWeight P.representativeWeight)
      (fun σ => ∑ a ∈ T, (∏ i, P.labelMass (a i)) * g (σ ∘ a)) =
      mean (uniformWeight (J → X))
        (fun x => if P.profile J x ∈ T then g x else 0) := by
  rw [mean_finset_sum (piWeight P.representativeWeight) T
    (fun a σ => (∏ i, P.labelMass (a i)) * g (σ ∘ a))]
  have heq : (∑ a ∈ T, mean (piWeight P.representativeWeight)
      (fun σ => (∏ i, P.labelMass (a i)) * g (σ ∘ a))) =
      ∑ a ∈ T, mean (uniformWeight (J → X))
        (fun x => indicator (labelCell (P.profile J) a) x * g x) :=
    Finset.sum_congr rfl fun a ha => P.mean_representative_profile a (hT a ha) g
  rw [heq, ← mean_finset_sum (uniformWeight (J → X)) T
    (fun a x => indicator (labelCell (P.profile J) a) x * g x)]
  congr 1
  funext x
  rw [← Finset.sum_mul]
  have hsum : (∑ a ∈ T, indicator (labelCell (P.profile J) a) x) =
      if P.profile J x ∈ T then (1 : ℝ) else 0 := by
    simp only [indicator, mem_labelCell]
    rw [Finset.sum_ite_eq]
  rw [hsum]
  by_cases hx : P.profile J x ∈ T <;> simp only [hx, ite_true, ite_false, one_mul, zero_mul]

end SingletonTransfer.Regularity.UnaryPartition
