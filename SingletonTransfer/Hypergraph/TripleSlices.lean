module

public import SingletonTransfer.Hypergraph.TestSystem
public import Mathlib.Order.Fin.Tuple
public import Mathlib.Tactic.FinCases

/-! Exact decomposition of ordered triple events by their first coordinate. -/

@[expose] public section

namespace SingletonTransfer

open scoped BigOperators

universe u v
variable {V : Type u} [Fintype V]

def tripleTuple (v : V) (ab : V × V) : Fin 3 → V := ![v,ab.1,ab.2]

def tripleEquiv (V : Type u) : (Fin 3 → V) ≃ V × (V × V) where
  toFun x := (x 0,x 1,x 2)
  invFun x := tripleTuple x.1 x.2
  left_inv x := by funext i; fin_cases i <;> rfl
  right_inv x := by cases x with | mk v ab => cases ab; rfl

theorem sum_triples {A : Type v} [AddCommMonoid A] (f : (Fin 3 → V) → A) :
    ∑ x, f x = ∑ v, ∑ ab : V × V, f (tripleTuple v ab) := by
  rw [← (tripleEquiv V).symm.sum_comp f,Fintype.sum_prod_type]
  rfl

theorem card_triple_slices [DecidableEq V] (S : Finset (Fin 3 → V)) :
    S.card = ∑ v, ((Finset.univ : Finset (V × V)).filter
      (fun ab => tripleTuple v ab ∈ S)).card := by
  classical
  have he : S.card = ∑ x : Fin 3 → V, if x ∈ S then 1 else 0 := by simp
  rw [he,sum_triples]
  simp only [Finset.card_filter]

end SingletonTransfer
