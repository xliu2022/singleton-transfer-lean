module

public import SingletonTransfer.Weighted.TwoPositionRemainder

/-! # Filling two reserved positions in an actual retained tuple -/

@[expose] public section

namespace SingletonTransfer.PrescribedInjection

open Finset

universe u v

variable {P : Type u} [Fintype P] [DecidableEq P] {X : Type v}

def fillTwo (p q : P) (a : twoRest p q → X) (x y : X) (j : P) : X :=
  if hp : j = p then x else if hq : j = q then y else a ⟨j, mem_twoRest.mpr ⟨hp, hq⟩⟩

@[simp] theorem fillTwo_left (p q : P) (a : twoRest p q → X) (x y : X) :
    fillTwo p q a x y p = x := by simp only [fillTwo, dite_true]

theorem fillTwo_right {p q : P} (hpq : p ≠ q) (a : twoRest p q → X) (x y : X) :
    fillTwo p q a x y q = y := by simp only [fillTwo, hpq.symm, dite_false, dite_true]

@[simp] theorem fillTwo_retained (p q : P) (a : twoRest p q → X) (x y : X)
    (j : twoRest p q) : fillTwo p q a x y j.val = a j := by
  simp only [fillTwo, (mem_twoRest.mp j.property).1, (mem_twoRest.mp j.property).2, dite_false]

theorem image_fillTwo [DecidableEq X] {p q : P} (hpq : p ≠ q)
    (a : twoRest p q → X) (x y : X) :
    univ.image (fillTwo p q a x y) = insert x (insert y (univ.image a)) := by
  ext z
  simp only [mem_image, mem_univ, true_and, mem_insert]
  constructor
  · rintro ⟨j, rfl⟩
    by_cases hp : j = p
    · subst j
      exact Or.inl (fillTwo_left p q a x y)
    · by_cases hq : j = q
      · subst j
        exact Or.inr (Or.inl (fillTwo_right hpq a x y))
      · exact Or.inr (Or.inr ⟨⟨j, mem_twoRest.mpr ⟨hp, hq⟩⟩,
          (fillTwo_retained p q a x y _).symm⟩)
  · rintro (hz | hz | ⟨j, hj⟩)
    · exact ⟨p, (fillTwo_left p q a x y).trans hz.symm⟩
    · exact ⟨q, (fillTwo_right hpq a x y).trans hz.symm⟩
    · exact ⟨j.val, (fillTwo_retained p q a x y j).trans hj⟩

theorem fillTwo_comp {Y : Type*} (f : X → Y) (p q : P)
    (a : twoRest p q → X) (x y : X) :
    f ∘ fillTwo p q a x y = fillTwo p q (f ∘ a) (f x) (f y) := by
  funext j
  dsimp only [fillTwo, Function.comp_apply]
  split_ifs <;> rfl

end SingletonTransfer.PrescribedInjection
