module

public import SingletonTransfer.Weighted.PrescribedRetainedPositions

/-!
# Assembling the original pins and an actual retained injection

The resulting map is injective on the union of prescribed and retained
positions. Its unused values are exactly the remaining values after the
retained injection inside the original unused-value set.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.PrescribedInjection

open Finset

universe u v

attribute [local instance] Classical.propDecidable

variable {P : Type u} {X : Type v} [Fintype P] [Fintype X]
  [DecidableEq P] [DecidableEq X] {S : Finset P}

def assembleRetained (a : S ↪ X) (R : Finset P)
    (b : Fin (retainedCount S R) ↪ FreeVal a) : (S ∪ R : Finset P) ↪ X where
  toFun p := if hp : p.val ∈ S then a ⟨p.val, hp⟩
    else (b (Fintype.equivFin (RetainedPos S R)
      ⟨p.val, (mem_union.mp p.property).resolve_left hp, hp⟩)).val
  inj' := by
    intro p q hpq
    dsimp only at hpq
    split_ifs at hpq with hp hq hq
    · exact Subtype.ext (congrArg (fun z : S => z.val) (a.injective hpq))
    · exact ((b (Fintype.equivFin (RetainedPos S R)
        ⟨q.val, (mem_union.mp q.property).resolve_left hq, hq⟩)).property
        ⟨⟨p.val, hp⟩, hpq⟩).elim
    · exact ((b (Fintype.equivFin (RetainedPos S R)
        ⟨p.val, (mem_union.mp p.property).resolve_left hp, hp⟩)).property
        ⟨⟨q.val, hq⟩, hpq.symm⟩).elim
    · apply Subtype.ext
      have hidx := b.injective (Subtype.ext hpq)
      exact congrArg (fun z : RetainedPos S R => z.val)
        ((Fintype.equivFin (RetainedPos S R)).injective hidx)

omit [Fintype X] [DecidableEq X] in
theorem assembleRetained_fixed (a : S ↪ X) (R : Finset P)
    (b : Fin (retainedCount S R) ↪ FreeVal a) (p : S) :
    assembleRetained a R b ⟨p.val, mem_union_left R p.property⟩ = a p := by
  change (if hp : p.val ∈ S then a ⟨p.val, hp⟩ else _) = a p
  rw [dite_eq_left p.property]

omit [Fintype X] [DecidableEq X] in
theorem assembleRetained_free (a : S ↪ X) (R : Finset P)
    (b : Fin (retainedCount S R) ↪ FreeVal a) (p : RetainedPos S R) :
    assembleRetained a R b ⟨p.val, mem_union_right S p.property.1⟩ =
      (b (Fintype.equivFin (RetainedPos S R) p)).val := by
  change (if hp : p.val ∈ S then a ⟨p.val, hp⟩ else _) = _
  rw [dite_eq_right p.property.2]

omit [Fintype X] [DecidableEq X] in
theorem assembleRetained_range (a : S ↪ X) (R : Finset P)
    (b : Fin (retainedCount S R) ↪ FreeVal a) (x : X) :
    x ∈ Set.range (assembleRetained a R b : (S ∪ R : Finset P) → X) ↔
      x ∈ Set.range (a : S → X) ∨ ∃ j, (b j).val = x := by
  constructor
  · rintro ⟨p, hp⟩
    by_cases hs : p.val ∈ S
    · left
      exact ⟨⟨p.val, hs⟩, (assembleRetained_fixed a R b ⟨p.val, hs⟩).symm.trans hp⟩
    · right
      have hr := (mem_union.mp p.property).resolve_left hs
      exact ⟨Fintype.equivFin (RetainedPos S R) ⟨p.val, hr, hs⟩,
        (assembleRetained_free a R b ⟨p.val, hr, hs⟩).symm.trans hp⟩
  · rintro (⟨p, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨⟨p.val, mem_union_left R p.property⟩, assembleRetained_fixed a R b p⟩
    · let p := (Fintype.equivFin (RetainedPos S R)).symm j
      refine ⟨⟨p.val, mem_union_right S p.property.1⟩, ?_⟩
      rw [assembleRetained_free]
      exact congrArg (fun z => (b z).val) ((Fintype.equivFin (RetainedPos S R)).apply_symm_apply j)

def unusedRetainedEquiv (a : S ↪ X) (R : Finset P)
    (b : Fin (retainedCount S R) ↪ FreeVal a) :
    FreeVal (assembleRetained a R b) ≃
      {x : FreeVal a // x ∉ Set.range (b : Fin (retainedCount S R) → FreeVal a)} where
  toFun x := ⟨⟨x.val, fun hx => x.property ((assembleRetained_range a R b x.val).mpr (Or.inl hx))⟩,
    by
      rintro ⟨j, hj⟩
      exact x.property ((assembleRetained_range a R b x.val).mpr
        (Or.inr ⟨j, congrArg Subtype.val hj⟩))⟩
  invFun x := ⟨x.val.val, by
    intro hx
    obtain hx | ⟨j, hj⟩ := (assembleRetained_range a R b x.val.val).mp hx
    · exact x.val.property hx
    · exact x.property ⟨j, Subtype.ext hj⟩⟩
  left_inv x := rfl
  right_inv x := rfl

def remainingRetainedEquiv (a : S ↪ X) (R : Finset P)
    (b : Fin (retainedCount S R) ↪ FreeVal a) :
    FreeVal (assembleRetained a R b) ≃ InjectionChannel.remaining b :=
  (unusedRetainedEquiv a R b).trans (InjectionChannel.remainingEquiv b)

omit [Fintype X] [DecidableEq X] in
theorem readRetained_eq_assembled (a : S ↪ X) (R : Finset P)
    (b : Fin (retainedCount S R) ↪ FreeVal a) (p : R) :
    readRetained a R b p = assembleRetained a R b ⟨p.val, mem_union_right S p.property⟩ := by
  by_cases hp : p.val ∈ S
  · rw [readRetained, dite_eq_left hp]
    exact (assembleRetained_fixed a R b ⟨p.val, hp⟩).symm
  · rw [readRetained, dite_eq_right hp]
    exact (assembleRetained_free a R b ⟨p.val, p.property, hp⟩).symm

end SingletonTransfer.PrescribedInjection
