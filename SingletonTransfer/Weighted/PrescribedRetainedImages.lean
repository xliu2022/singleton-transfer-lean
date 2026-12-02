module

public import SingletonTransfer.Weighted.TwoPositionRemainder

/-! # Exact images of the actual prescribed and retained partial injections -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.PrescribedInjection

open Finset InjectionChannel

universe u v

variable {P : Type u} {X : Type v} [Fintype P] [DecidableEq P]
  [Fintype X] [DecidableEq X] {S : Finset P}

omit [Fintype P] [DecidableEq P] [Fintype X] in
theorem mem_used_iff_range (a : S ↪ X) (x : X) : x ∈ used a ↔ x ∈ Set.range (a : S → X) := by
  simp only [used, mem_image, mem_univ, true_and, Set.mem_range]

omit [Fintype X] in
theorem used_assembleRetained (a : S ↪ X) (R : Finset P)
    (b : Fin (retainedCount S R) ↪ FreeVal a) :
    used (assembleRetained a R b) = used a ∪ used (retainedValues a R b) := by
  ext x
  simp only [mem_used_iff_range, mem_union, Set.mem_range]
  constructor
  · rintro ⟨p, hp⟩
    by_cases hs : p.val ∈ S
    · left
      exact ⟨⟨p.val, hs⟩, (assembleRetained_fixed a R b ⟨p.val, hs⟩).symm.trans hp⟩
    · right
      have hr := (mem_union.mp p.property).resolve_left hs
      exact ⟨⟨p.val, hr⟩, (readRetained_eq_assembled a R b ⟨p.val, hr⟩).trans hp⟩
  · rintro (⟨p, rfl⟩ | ⟨p, rfl⟩)
    · exact ⟨⟨p.val, mem_union_left R p.property⟩, assembleRetained_fixed a R b p⟩
    · exact ⟨⟨p.val, mem_union_right S p.property⟩, (readRetained_eq_assembled a R b p).symm⟩

omit [Fintype X] in
theorem used_assembleRetained_of_subset (a : S ↪ X) (R : Finset P)
    (b : Fin (retainedCount S R) ↪ FreeVal a) (hS : S ⊆ R) :
    used (assembleRetained a R b) = used (retainedValues a R b) := by
  rw [used_assembleRetained]
  apply union_eq_right.mpr
  intro x hx
  obtain ⟨p, rfl⟩ := (mem_used_iff_range a x).mp hx
  apply (mem_used_iff_range _ _).mpr
  refine ⟨⟨p.val, hS p.property⟩, ?_⟩
  exact (readRetained_eq_assembled a R b _).trans (assembleRetained_fixed a R b p)

omit [Fintype X] in
theorem used_assembleRetained_two_free (a : S ↪ X) {p q : P}
    (hp : p ∉ S) (hq : q ∉ S)
    (b : Fin (retainedCount S (twoRest p q)) ↪ FreeVal a) :
    used (assembleRetained a (twoRest p q) b) = used (retainedValues a (twoRest p q) b) := by
  apply used_assembleRetained_of_subset
  intro j hj
  exact mem_twoRest.mpr ⟨fun h => hp (h ▸ hj), fun h => hq (h ▸ hj)⟩

omit [Fintype X] in
theorem used_assembleRetained_one_fixed (a : S ↪ X) {p q : P}
    (hp : p ∈ S) (hq : q ∉ S)
    (b : Fin (retainedCount S (twoRest p q)) ↪ FreeVal a) :
    used (assembleRetained a (twoRest p q) b) =
      insert (a ⟨p, hp⟩) (used (retainedValues a (twoRest p q) b)) := by
  rw [used_assembleRetained]
  ext x
  simp only [mem_union, mem_insert, mem_used_iff_range, Set.mem_range]
  constructor
  · rintro (⟨j, rfl⟩ | h)
    · by_cases hj : j.val = p
      · exact Or.inl (congrArg a (Subtype.ext hj))
      · right
        have hjR : j.val ∈ twoRest p q := mem_twoRest.mpr
          ⟨hj, fun he => hq (he ▸ j.property)⟩
        exact ⟨⟨j.val, hjR⟩, (readRetained_eq_assembled a _ b _).trans
          (assembleRetained_fixed a _ b j)⟩
    · exact Or.inr h
  · rintro (rfl | h)
    · exact Or.inl ⟨⟨p, hp⟩, rfl⟩
    · exact Or.inr h

end SingletonTransfer.PrescribedInjection
