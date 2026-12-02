module

public import SingletonTransfer.Weighted.TwoPositionFill
public import SingletonTransfer.Hypergraph.OneFreeCoordinate

/-! Ordered completion prefixes retain the original position names. -/

@[expose] public section

namespace SingletonTransfer.PrescribedInjection

open TestSystem Finset

universe u
variable {k : ℕ} {X : Type u}

def fillPrefix (p q : Fin k) (a : twoRest p q → X) (x : X) : OtherPositions q → X :=
  fun j => if hp : j.val = p then x else a ⟨j.val,mem_twoRest.mpr ⟨hp,j.property⟩⟩

@[simp] theorem fillPrefix_fixed {p q : Fin k} (hpq : p ≠ q)
    (a : twoRest p q → X) (x : X) : fillPrefix p q a x ⟨p,hpq⟩ = x := by
  simp only [fillPrefix,dite_true]

@[simp] theorem fillPrefix_retained (p q : Fin k) (a : twoRest p q → X) (x : X)
    (j : twoRest p q) : fillPrefix p q a x ⟨j.val,(mem_twoRest.mp j.property).2⟩ = a j := by
  simp only [fillPrefix,(mem_twoRest.mp j.property).1,dite_false]

theorem completeTuple_fillPrefix {p q : Fin k} (hpq : p ≠ q)
    (a : twoRest p q → X) (x y : X) :
    completeTuple q (fillPrefix p q a x) y = fillTwo p q a x y := by
  funext j
  by_cases hjp : j = p
  · subst j
    simp only [completeTuple,hpq,fillPrefix,dite_false,dite_true,fillTwo_left]
  · by_cases hjq : j = q
    · subst j
      rw [completeTuple_free,fillTwo_right hpq]
    · simp only [completeTuple,hjq,dite_false,fillPrefix,hjp,fillTwo]

theorem fillPrefix_injective {p q : Fin k} (a : twoRest p q → X) {x : X}
    (ha : Function.Injective a) (hx : ∀ j, x ≠ a j) :
    Function.Injective (fillPrefix p q a x) := by
  intro i j hij
  apply Subtype.ext
  by_cases hi : i.val = p
  · by_cases hj : j.val = p
    · exact hi.trans hj.symm
    · have hh : x = a ⟨j.val,mem_twoRest.mpr ⟨hj,j.property⟩⟩ := by
        simpa only [fillPrefix,hi,hj,dite_true,dite_false] using hij
      exact (hx _ hh).elim
  · by_cases hj : j.val = p
    · have hh : a ⟨i.val,mem_twoRest.mpr ⟨hi,i.property⟩⟩ = x := by
        simpa only [fillPrefix,hi,hj,dite_true,dite_false] using hij
      exact (hx _ hh.symm).elim
    · have hh : a ⟨i.val,mem_twoRest.mpr ⟨hi,i.property⟩⟩ =
          a ⟨j.val,mem_twoRest.mpr ⟨hj,j.property⟩⟩ := by
        simpa only [fillPrefix,hi,hj,dite_false] using hij
      exact congrArg (fun z : twoRest p q => z.val) (ha hh)

def swapRetained (p q : Fin k) (a : twoRest p q → X) : twoRest q p → X :=
  fun j => a ⟨j.val,mem_twoRest.mpr ⟨(mem_twoRest.mp j.property).2,(mem_twoRest.mp j.property).1⟩⟩

theorem swapRetained_injective {p q : Fin k} {a : twoRest p q → X}
    (ha : Function.Injective a) : Function.Injective (swapRetained p q a) := by
  intro i j hij
  exact Subtype.ext (congrArg (fun z : twoRest p q => z.val) (ha hij))

theorem fillTwo_swap {p q : Fin k} (hpq : p ≠ q) (a : twoRest p q → X) (x y : X) :
    fillTwo q p (swapRetained p q a) y x = fillTwo p q a x y := by
  funext j
  by_cases hjp : j = p
  · subst j
    rw [fillTwo_right hpq.symm,fillTwo_left]
  · by_cases hjq : j = q
    · subst j
      rw [fillTwo_left,fillTwo_right hpq]
    · simp only [fillTwo,hjp,hjq,dite_false,swapRetained]

end SingletonTransfer.PrescribedInjection
