module

public import SingletonTransfer.Hypergraph.Faces
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Sum a function over all codimension-one faces of an actual edge. -/

@[expose] public section

namespace SingletonTransfer.KGraph

open scoped BigOperators
universe u v

theorem sum_faceTuple {k : ℕ} {V : Type u} [Fintype V] [LinearOrder V]
    {A : Type v} [AddCommMonoid A] (f : Face (k-1) V → A)
    (e : Finset V) (he : e.card = k) (hk : 0 < k) :
    (∑ i : Fin k, f (faceTuple e he i)) =
      ∑ s : Face (k-1) V with s.val ⊆ e, f s := by
  classical
  apply Finset.sum_bij (fun i _ => faceTuple e he i)
  · intro i _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, faceTuple_subset e he i⟩
  · intro i _ j _ hij
    exact faceTuple_injective e he hij
  · intro s hs
    obtain ⟨i,hi⟩ := faceTuple_surjective e he hk s (Finset.mem_filter.mp hs).2
    exact ⟨i,Finset.mem_univ _,hi⟩
  · intro i _
    rfl

end SingletonTransfer.KGraph
