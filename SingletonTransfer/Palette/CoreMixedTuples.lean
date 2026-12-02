module

public import SingletonTransfer.Palette.CoreFacePalette

/-! # A literal ordering of a core face followed by one auxiliary extension -/

@[expose] public section

namespace SingletonTransfer.CoreFacePalette

universe u v

variable {m : ℕ} {B : Type u} {A : Type v}

def mixedTuple (a : Fin (m + 1) → B) (x : A) : Fin (m + 2) → B ⊕ A :=
  Fin.cons (Sum.inl (a 0)) (Fin.cons (Sum.inr x) (fun j : Fin m => Sum.inl (a j.succ)))

@[simp] theorem mixedTuple_zero (a : Fin (m + 1) → B) (x : A) :
    mixedTuple a x 0 = Sum.inl (a 0) := rfl

@[simp] theorem mixedTuple_one (a : Fin (m + 1) → B) (x : A) :
    mixedTuple a x 1 = Sum.inr x := rfl

@[simp] theorem mixedTuple_succ_succ (a : Fin (m + 1) → B) (x : A) (j : Fin m) :
    mixedTuple a x j.succ.succ = Sum.inl (a j.succ) := rfl

variable [DecidableEq B] [DecidableEq A]

theorem tupleEdge_mixedTuple (a : Fin (m + 1) → B) (x : A) :
    KGraph.tupleEdge (mixedTuple a x) = (KGraph.tupleEdge a).disjSum {x} := by
  ext v
  cases v with
  | inl b => simp [KGraph.mem_tupleEdge, mixedTuple, Fin.exists_fin_succ]
  | inr y => simp [KGraph.mem_tupleEdge, mixedTuple, Fin.exists_fin_succ, eq_comm]

end SingletonTransfer.CoreFacePalette
