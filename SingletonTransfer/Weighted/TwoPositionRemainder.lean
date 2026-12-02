module

public import SingletonTransfer.Weighted.PrescribedRetainedAssembly

/-! # Retained positions after reserving any two distinct positions -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.PrescribedInjection

open Finset

universe u v

variable {P : Type u} [Fintype P] [DecidableEq P]

def twoRest (p q : P) : Finset P := univ \ {p, q}

@[simp] theorem mem_twoRest {p q j : P} : j ∈ twoRest p q ↔ j ≠ p ∧ j ≠ q := by
  simp [twoRest, not_or]

@[simp] theorem left_not_mem_twoRest (p q : P) : p ∉ twoRest p q := by simp

@[simp] theorem right_not_mem_twoRest (p q : P) : q ∉ twoRest p q := by simp

theorem twoRest_union_pair (p q : P) : twoRest p q ∪ {p, q} = univ :=
  sdiff_union_of_subset (subset_univ _)

theorem card_twoRest_add_two {p q : P} (hpq : p ≠ q) :
    (twoRest p q).card + 2 = Fintype.card P := by
  have h := card_sdiff_add_card_eq_card (subset_univ ({p, q} : Finset P))
  simpa only [twoRest, card_univ, card_pair hpq] using h

theorem union_twoRest_of_free {S : Finset P} {p q : P} (hp : p ∉ S) (hq : q ∉ S) :
    S ∪ twoRest p q = twoRest p q := by
  apply union_eq_right.mpr
  intro j hj
  exact mem_twoRest.mpr ⟨fun h => hp (h ▸ hj), fun h => hq (h ▸ hj)⟩

theorem union_twoRest_of_one_fixed {S : Finset P} {p q : P} (hp : p ∈ S) (hq : q ∉ S) :
    S ∪ twoRest p q = insert p (twoRest p q) := by
  ext j
  simp only [mem_union, mem_insert, mem_twoRest]
  constructor
  · rintro (hj | hj)
    · by_cases h : j = p
      · exact Or.inl h
      · exact Or.inr ⟨h, fun he => hq (he ▸ hj)⟩
    · exact Or.inr hj
  · rintro (rfl | hj)
    · exact Or.inl hp
    · exact Or.inr hj

variable {X : Type v} [Fintype X] [DecidableEq X] {S : Finset P}

omit [Fintype X] [DecidableEq X] in
theorem readRetained_injective (a : S ↪ X) (R : Finset P)
    (b : Fin (retainedCount S R) ↪ FreeVal a) : Function.Injective (readRetained a R b) := by
  intro p q hpq
  simp only [readRetained_eq_assembled] at hpq
  exact Subtype.ext (congrArg (fun z : (S ∪ R : Finset P) => z.val)
    ((assembleRetained a R b).injective hpq))

def retainedValues (a : S ↪ X) (R : Finset P)
    (b : Fin (retainedCount S R) ↪ FreeVal a) : R ↪ X :=
  ⟨readRetained a R b, readRetained_injective a R b⟩

end SingletonTransfer.PrescribedInjection
