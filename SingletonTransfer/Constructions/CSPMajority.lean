module

public import SingletonTransfer.Constructions.FiniteCSP
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Exact finite majority fibers, without any asymptotic rounding loss. -/

@[expose] public section

namespace SingletonTransfer.FiniteCSP

open Finset
open scoped BigOperators

theorem exists_majority_label {n q : ℕ} (hq : 0 < q) (σ : Fin n → Fin q) :
    ∃ c : Fin q, n ≤ q * (univ.filter (fun x => σ x = c)).card := by
  obtain ⟨c,_,hmax⟩ := Finset.exists_max_image (univ : Finset (Fin q))
    (fun c => (univ.filter (fun x => σ x = c)).card) ⟨⟨0,hq⟩,mem_univ _⟩
  have hsum : (∑ c : Fin q, (univ.filter (fun x => σ x = c)).card) = n := by
    simpa only [mem_univ, filter_true, card_univ, Fintype.card_fin] using
      sum_card_fiberwise_eq_card_filter (univ : Finset (Fin n)) univ σ
  refine ⟨c, ?_⟩
  calc
    n = ∑ c : Fin q, (univ.filter (fun x => σ x = c)).card := hsum.symm
    _ ≤ ∑ _d : Fin q, (univ.filter (fun x => σ x = c)).card := sum_le_sum (fun d hd => hmax d hd)
    _ = _ := by simp

end SingletonTransfer.FiniteCSP
