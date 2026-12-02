module

public import SingletonTransfer.Weighted.SetSections

/-!
# Coordinate filters and actual weighted sections

Filtering a product set by a condition in one coordinate preserves exactly
the corresponding sections. The identities below retain every fiber and
do not impose positivity on individual atoms.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.WeightedKernel

open scoped BigOperators

universe u v
variable {ι : Type u} {X : ι → Type v} [Fintype ι] [DecidableEq ι]
  [∀ i, Fintype (X i)]

attribute [local instance] Classical.propDecidable

theorem coordinateSection_filter_coordinate (F : Finset (∀ i, X i)) (i : ι)
    (p : X i → Prop) (a : X i) :
    coordinateSection (F.filter fun x => p (x i)) i a =
      if p a then coordinateSection F i a else ∅ := by
  classical
  ext w
  by_cases h : p a <;> simp [coordinateSection, Equiv.piSplitAt, h]

theorem mass_filter_coordinate_eq_sum {μ : ∀ i, X i → ℝ}
    (hμ : ∀ i, Palette.IsProbabilityWeight (μ i))
    (F : Finset (∀ i, X i)) (i : ι) (p : X i → Prop) :
    mass (piWeight μ) (F.filter fun x => p (x i)) =
      ∑ a, μ i a * (if p a then
        mass (piWeight (fun j : {j // j ≠ i} => μ j)) (coordinateSection F i a) else 0) := by
  rw [mass_eq_sum_coordinateSection hμ]
  apply Finset.sum_congr rfl
  intro a _
  rw [coordinateSection_filter_coordinate]
  by_cases h : p a <;> simp only [h, ite_true, ite_false, mass, Finset.sum_empty]

omit [DecidableEq ι] [∀ i, Fintype (X i)] in
theorem mass_filter_coordinate_add_compl (F : Finset (∀ i, X i))
    (μ : ∀ i, X i → ℝ) (i : ι) (p : X i → Prop) :
    mass (piWeight μ) (F.filter fun x => p (x i)) +
      mass (piWeight μ) (F.filter fun x => ¬ p (x i)) = mass (piWeight μ) F := by
  classical
  exact Finset.sum_filter_add_sum_filter_not F (fun x => p (x i)) _

end SingletonTransfer.WeightedKernel
