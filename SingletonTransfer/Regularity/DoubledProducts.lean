module

public import SingletonTransfer.Regularity.DoubledComplex

/-!
# Density products in a doubled complex

Faces inside the common index set occur once. Every other face occurs
twice, so the density product is the shared product times the square of
the outside product.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.PartiteComplex

open scoped BigOperators

universe u

attribute [local instance] Classical.propDecidable

variable {I : Type u} [DecidableEq I]

theorem card_doubledFaces_le (X : Finset I) (H : Finset (Finset I)) :
    (doubledFaces X H).card ≤ 2 * H.card := by
  calc
    _ ≤ (H.image (fun Y => Y.image (leftCopy X))).card +
        (H.image (fun Y => Y.image (rightCopy X))).card := Finset.card_union_le _ _
    _ ≤ H.card + H.card := Nat.add_le_add (Finset.card_image_le) (Finset.card_image_le)
    _ = _ := by omega

/-- Shared second-copy faces are already present in the first copy. -/
theorem doubledFaces_eq_union_outside (X : Finset I) (H : Finset (Finset I)) :
    doubledFaces X H = H.image (fun Y => Y.image (leftCopy X)) ∪
      (H.filter fun Y => ¬ Y ⊆ X).image (fun Y => Y.image (rightCopy X)) := by
  ext Z
  rw [mem_doubledFaces, Finset.mem_union, Finset.mem_image, Finset.mem_image]
  constructor
  · rintro (⟨Y, hY, heq⟩ | ⟨Y, hY, heq⟩)
    · exact Or.inl ⟨Y, hY, heq⟩
    · by_cases hYX : Y ⊆ X
      · exact Or.inl ⟨Y, hY, ((image_left_eq_right_iff X Y Y).mpr ⟨rfl, hYX⟩).trans heq⟩
      · exact Or.inr ⟨Y, Finset.mem_filter.mpr ⟨hY, hYX⟩, heq⟩
  · rintro (⟨Y, hY, heq⟩ | ⟨Y, hY, heq⟩)
    · exact Or.inl ⟨Y, hY, heq⟩
    · exact Or.inr ⟨Y, (Finset.mem_filter.mp hY).1, heq⟩

theorem disjoint_left_outside_right (X : Finset I) (H : Finset (Finset I)) :
    Disjoint (H.image (fun Y => Y.image (leftCopy X)))
      ((H.filter fun Y => ¬ Y ⊆ X).image (fun Y => Y.image (rightCopy X))) := by
  apply Finset.disjoint_left.mpr
  intro Z hL hR
  obtain ⟨Y, _, rfl⟩ := Finset.mem_image.mp hL
  obtain ⟨Y', hY', heq⟩ := Finset.mem_image.mp hR
  obtain ⟨hYY', hYX⟩ := (image_left_eq_right_iff X Y Y').mp heq.symm
  subst Y'
  exact (Finset.mem_filter.mp hY').2 hYX

/-- The two-copy product equals the original product times the outside
product, including when one of the products is zero. -/
theorem prod_doubledFaces_eq_mul (X : Finset I) (H : Finset (Finset I))
    (d : Finset I → ℝ) :
    (∏ Z ∈ doubledFaces X H, d (Z.image (doubledType X))) =
      (∏ Y ∈ H, d Y) * (∏ Y ∈ H.filter (fun Y => ¬ Y ⊆ X), d Y) := by
  rw [doubledFaces_eq_union_outside,
    Finset.prod_union (disjoint_left_outside_right X H)]
  congr 1
  · rw [Finset.prod_image]
    · simp only [image_type_leftCopy]
    · intro Y _ Z _ hYZ
      have h := congrArg (Finset.image (doubledType X)) hYZ
      simpa only [image_type_leftCopy] using h
  · rw [Finset.prod_image]
    · simp only [image_type_rightCopy]
    · intro Y _ Z _ hYZ
      have h := congrArg (Finset.image (doubledType X)) hYZ
      simpa only [image_type_rightCopy] using h

/-- Shared lower densities occur once and outside lower densities twice. -/
theorem prod_doubledFaces (X : Finset I) (H : Finset (Finset I))
    (d : Finset I → ℝ) :
    (∏ Z ∈ doubledFaces X H, d (Z.image (doubledType X))) =
      (∏ Y ∈ H.filter (fun Y => Y ⊆ X), d Y) *
        (∏ Y ∈ H.filter (fun Y => ¬ Y ⊆ X), d Y) ^ 2 := by
  rw [prod_doubledFaces_eq_mul,
    ← Finset.prod_filter_mul_prod_filter_not H (fun Y => Y ⊆ X) d]
  ring

end SingletonTransfer.Regularity.PartiteComplex
