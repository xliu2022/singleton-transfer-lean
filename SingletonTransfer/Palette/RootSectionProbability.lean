module

public import SingletonTransfer.Palette.ShadowSelectorFibers

/-!
# Actual root probabilities on a coordinate line

The root fibers are disjoint. Their section masses sum to exactly the
probability of the line landing in the specified root set.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.WeightedKernel

open scoped BigOperators
open Palette

universe u v w
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
  {X : ι → Type v} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
  {W : Type w} {P : ∀ i, Palette 3 (X i)} {T : Palette 3 W}

attribute [local instance] Classical.propDecidable

def rootLineEvent (φ : Hom (pi P) T) (R : Finset W) (j : ι) (a : X j) :
    Finset (∀ i : {i // i ≠ j}, X i) :=
  Finset.univ.filter fun w => φ ((Equiv.piSplitAt j X).symm (a, w)) ∈ R

@[simp] theorem mem_rootLineEvent (φ : Hom (pi P) T) (R : Finset W)
    (j : ι) (a : X j) (w : ∀ i : {i // i ≠ j}, X i) :
    w ∈ rootLineEvent φ R j a ↔ φ ((Equiv.piSplitAt j X).symm (a, w)) ∈ R := by
  simp only [rootLineEvent, Finset.mem_filter, Finset.mem_univ, true_and]

theorem sum_productRootSectionMass (μ : ∀ i, X i → ℝ)
    (φ : Hom (pi P) T) (R : Finset W) (j : ι) (a : X j) :
    (∑ z : R, productRootSectionMass μ φ z.val j a) =
      mass (piWeight (fun i : {i // i ≠ j} => μ i)) (rootLineEvent φ R j a) := by
  classical
  simp only [productRootSectionMass, coordinateSection, productRootFiber, rootLineEvent,
    mass, Finset.sum_filter, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  rw [Finset.sum_coe_sort R (fun z =>
    if φ ((Equiv.piSplitAt j X).symm (a, w)) = z then
      piWeight (fun i : {i // i ≠ j} => μ i) w else 0)]
  simp [eq_comm]

theorem sum_productRootSectionMass_le_one {μ : ∀ i, X i → ℝ}
    (hμ : ∀ i, IsProbabilityWeight (μ i)) (φ : Hom (pi P) T)
    (R : Finset W) (j : ι) (a : X j) :
    (∑ z : R, productRootSectionMass μ φ z.val j a) ≤ 1 := by
  rw [sum_productRootSectionMass]
  exact mass_le_one (isProbabilityWeight_pi (fun i : {i // i ≠ j} => hμ i)) _

end SingletonTransfer.WeightedKernel
