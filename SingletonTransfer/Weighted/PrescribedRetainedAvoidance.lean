module

public import SingletonTransfer.Weighted.PrescribedRetainedImages

/-! Actual fixed values avoid every distinct retained position. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.PrescribedInjection

open Finset InjectionChannel

universe u v
variable {P : Type u} [Fintype P] [DecidableEq P]
  {X : Type v} [Fintype X] [DecidableEq X] {S : Finset P}

omit [Fintype X] [DecidableEq X] in
theorem fixed_not_range_retained (a : S ↪ X) (R : Finset P)
    (b : Fin (retainedCount S R) ↪ FreeVal a) (p : S) (hp : p.val ∉ R) :
    a p ∉ Set.range (retainedValues a R b : R → X) := by
  rintro ⟨j,hj⟩
  have he : assembleRetained a R b ⟨j.val,mem_union_right S j.property⟩ =
      assembleRetained a R b ⟨p.val,mem_union_left R p.property⟩ := by
    rw [← readRetained_eq_assembled,assembleRetained_fixed]
    exact hj
  have hval : j.val = p.val := congrArg (fun z : (S ∪ R : Finset P) => z.val)
    ((assembleRetained a R b).injective he)
  exact hp (hval ▸ j.property)

omit [Fintype X] in
theorem range_assembleRetained_one_fixed (a : S ↪ X) {p q : P}
    (hp : p ∈ S) (hq : q ∉ S)
    (b : Fin (retainedCount S (twoRest p q)) ↪ FreeVal a) (x : X) :
    x ∈ Set.range (assembleRetained a (twoRest p q) b : (S ∪ twoRest p q : Finset P) → X) ↔
      x = a ⟨p,hp⟩ ∨ x ∈ Set.range (retainedValues a (twoRest p q) b : twoRest p q → X) := by
  rw [← mem_used_iff_range,used_assembleRetained_one_fixed a hp hq,mem_insert,mem_used_iff_range]

omit [Fintype X] in
theorem range_assembleRetained_two_free (a : S ↪ X) {p q : P}
    (hp : p ∉ S) (hq : q ∉ S)
    (b : Fin (retainedCount S (twoRest p q)) ↪ FreeVal a) (x : X) :
    x ∈ Set.range (assembleRetained a (twoRest p q) b : (S ∪ twoRest p q : Finset P) → X) ↔
      x ∈ Set.range (retainedValues a (twoRest p q) b : twoRest p q → X) := by
  rw [← mem_used_iff_range,used_assembleRetained_two_free a hp hq,mem_used_iff_range]

omit [Fintype X] in
theorem range_assembleRetained_right_fixed (a : S ↪ X) {p q : P}
    (hp : p ∉ S) (hq : q ∈ S)
    (b : Fin (retainedCount S (twoRest p q)) ↪ FreeVal a) (x : X) :
    x ∈ Set.range (assembleRetained a (twoRest p q) b : (S ∪ twoRest p q : Finset P) → X) ↔
      x = a ⟨q,hq⟩ ∨ x ∈ Set.range (retainedValues a (twoRest p q) b : twoRest p q → X) := by
  have hswap : twoRest p q = twoRest q p := by ext j; simp only [mem_twoRest,and_comm]
  have haux : ∀ c : Fin (retainedCount S (twoRest p q)) ↪ FreeVal a, ∀ y : X,
      y ∈ Set.range (assembleRetained a (twoRest p q) c : (S ∪ twoRest p q : Finset P) → X) ↔
        y = a ⟨q,hq⟩ ∨ y ∈ Set.range (retainedValues a (twoRest p q) c : twoRest p q → X) := by
    rw [hswap]
    intro c y
    exact range_assembleRetained_one_fixed a hq hp c y
  exact haux b x

end SingletonTransfer.PrescribedInjection
