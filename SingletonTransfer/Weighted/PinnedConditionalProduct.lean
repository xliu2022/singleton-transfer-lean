module

public import SingletonTransfer.Weighted.PinnedProductChannel
public import SingletonTransfer.Weighted.PrescribedConditionalLaw

/-! # The actual independent conditional head law after all anchors are revealed -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.PinnedProduct

open Finset WeightedKernel PrescribedInjection
open scoped BigOperators

universe u v

variable {k : ℕ} {I : Type u} {X : Type v}
  [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]

def conditionalWeight (pins : Fin k ↪ I × X) (p : Fin k) (R : Finset (Fin k))
    (b : Tail pins R) : (I → X) → ℝ :=
  piWeight (fun i => conditionalLaw (values pins i) p R (b i))

theorem conditionalWeight_probability (pins : Fin k ↪ I × X)
    (horder : k ≤ Fintype.card X) (p : Fin k) (R : Finset (Fin k)) (hpR : p ∉ R)
    (b : Tail pins R) : Palette.IsProbabilityWeight (conditionalWeight pins p R b) :=
  isProbabilityWeight_pi (fun i => conditionalLaw_probability (values pins i)
    (by simpa using horder) p R hpR (b i))

theorem apply_anchorKernel_eq_conditionalMean (pins : Fin k ↪ I × X)
    (horder : k ≤ Fintype.card X) (p : Fin k) (R : Finset (Fin k)) (hpR : p ∉ R)
    (f : (I → X) → ℝ) (b : Tail pins R) :
    WeightedChannel.apply (headWeight pins p) (anchorKernel pins p R) f b =
      mean (conditionalWeight pins p R b) f := by
  unfold WeightedChannel.apply mean headWeight anchorKernel conditionalWeight
    piWeight WeightedChannel.piKernel
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.prod_mul_distrib]
  congr 1
  exact Finset.prod_congr rfl (fun i _ => retainedKernel_row (values pins i)
    (by simpa using horder) p R hpR (b i) (x i))

end SingletonTransfer.PinnedProduct
