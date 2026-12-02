module

public import SingletonTransfer.Regularity.DoubledAssignments
public import SingletonTransfer.Regularity.TypeMapPullback

/-!
# Doubled relation systems count actual fiber intersections

Pull the original relations to the two-copy face pattern. Its full domain
is exactly the pairs of valid original assignments sharing the selected
face. Thus lower-complex counting directly controls the overlap moment.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.PartiteComplex

open scoped BigOperators
open LocalVertices

universe u v

attribute [local instance] Classical.propDecidable

variable {I : Type u} [DecidableEq I] [Fintype I] {V : I → Type v}

omit [DecidableEq I] [Fintype I] in
@[simp] theorem alongSection_leftCopy (X : Finset I)
    (a : ∀ j : DoubleIndex X, V (doubledType X j)) :
    alongSection (doubledType X) (leftCopy X) (doubledType_leftCopy X) a =
      doubledLeftAssignment X a := rfl

@[simp] theorem alongSection_rightCopy (X : Finset I)
    (a : ∀ j : DoubleIndex X, V (doubledType X j)) :
    alongSection (doubledType X) (rightCopy X) (doubledType_rightCopy X) a =
      doubledRightAssignment X a := by
  funext i
  apply eq_of_heq
  apply (alongSection_heq (doubledType X) (rightCopy X)
    (doubledType_rightCopy X) a i).trans
  by_cases hi : i ∈ X
  · have hc : rightCopy X i = Sum.inl i := by
      exact dite_eq_left (α := DoubleIndex X)
        (t := fun _ => Sum.inl i) (e := fun h => Sum.inr ⟨i, h⟩) hi
    have hr : doubledRightAssignment X a i = a (Sum.inl i) := by
      simp [doubledRightAssignment, doubledLeftAssignment, joinGlobal, globalRestrict, hi]
      rfl
    exact (congr_arg_heq a hc).trans (heq_of_eq hr.symm)
  · have hc : rightCopy X i = Sum.inr ⟨i, hi⟩ := by
      exact dite_eq_right (α := DoubleIndex X)
        (t := fun _ => Sum.inl i) (e := fun h => Sum.inr ⟨i, h⟩) hi
    have hr : doubledRightAssignment X a i = a (Sum.inr ⟨i, hi⟩) := by
      simp [doubledRightAssignment, doubledOutsideAssignment, joinGlobal, hi]
      rfl
    exact (congr_arg_heq a hc).trans (heq_of_eq hr.symm)

variable [∀ i, Fintype (V i)]

/-- The actual doubled domain imposes each original relation on both copies. -/
theorem globalDomain_doubled_eq (R : ∀ Y : Finset I, Finset (LocalVertices V Y))
    (H : Finset (Finset I)) (X : Finset I) :
    globalDomain (pullbackRelations (doubledType X) R) (doubledFaces X H) =
      doubledAssignmentDomain (globalDomain R H) X := by
  ext a
  rw [mem_globalDomain, mem_doubledAssignmentDomain, mem_globalDomain, mem_globalDomain]
  constructor
  · intro h
    constructor
    · intro Y hY
      have ht := h (Y.image (leftCopy X))
        ((mem_doubledFaces X H _).mpr (Or.inl ⟨Y, hY, rfl⟩))
      simpa only [globalRestrict_mem_pullbackRelations_section
        (doubledType X) (leftCopy X) (doubledType_leftCopy X), alongSection_leftCopy]
        using ht
    · intro Y hY
      have ht := h (Y.image (rightCopy X))
        ((mem_doubledFaces X H _).mpr (Or.inr ⟨Y, hY, rfl⟩))
      simpa only [globalRestrict_mem_pullbackRelations_section
        (doubledType X) (rightCopy X) (doubledType_rightCopy X), alongSection_rightCopy]
        using ht
  · rintro ⟨hl, hr⟩ Z hZ
    rcases (mem_doubledFaces X H Z).mp hZ with ⟨Y, hY, rfl⟩ | ⟨Y, hY, rfl⟩
    · simpa only [globalRestrict_mem_pullbackRelations_section
        (doubledType X) (leftCopy X) (doubledType_leftCopy X), alongSection_leftCopy]
        using hl Y hY
    · simpa only [globalRestrict_mem_pullbackRelations_section
        (doubledType X) (rightCopy X) (doubledType_rightCopy X), alongSection_rightCopy]
        using hr Y hY

/-- Exact count of all pairs of original fibers. Diagonal outside pairs
are retained, and empty clusters are allowed. -/
theorem card_globalDomain_doubled (R : ∀ Y : Finset I, Finset (LocalVertices V Y))
    (H : Finset (Finset I)) (X : Finset I) :
    (globalDomain (pullbackRelations (doubledType X) R) (doubledFaces X H)).card =
      ∑ b : LocalVertices V (Finset.univ \ X),
        ∑ c : LocalVertices V (Finset.univ \ X),
          (fiber (globalDomain R H) X b ∩ fiber (globalDomain R H) X c).card := by
  rw [globalDomain_doubled_eq, card_doubledAssignmentDomain]

/-- The same exact overlap identity in the real-valued counting normalization. -/
theorem cast_card_globalDomain_doubled
    (R : ∀ Y : Finset I, Finset (LocalVertices V Y))
    (H : Finset (Finset I)) (X : Finset I) :
    ((globalDomain (pullbackRelations (doubledType X) R) (doubledFaces X H)).card : ℝ) =
      ∑ b : LocalVertices V (Finset.univ \ X),
        ∑ c : LocalVertices V (Finset.univ \ X),
          ((fiber (globalDomain R H) X b ∩ fiber (globalDomain R H) X c).card : ℝ) := by
  exact_mod_cast card_globalDomain_doubled R H X

end SingletonTransfer.Regularity.PartiteComplex
