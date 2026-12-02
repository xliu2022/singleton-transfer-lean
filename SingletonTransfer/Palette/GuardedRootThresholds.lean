module

public import SingletonTransfer.Palette.GuardedJoinSections

/-! A root label with three sufficiently large full-vertex sections cannot contain an ordered tuple. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Palette

open Finset WeightedKernel Reduced.Sampling InjectionChannel

universe u v w
variable {I : Type u} [Fintype I] [DecidableEq I]
  {V : I → Type v} {X : I → Type w}
  [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

theorem Independent.guarded_three_sections_forbid_tuple {P : ∀ i, Palette 3 (V i)}
    {U : Finset (∀ i, V i)} (hU : (pi P).Independent U) (g : ∀ i, X i → V i)
    (hR : ∀ i, (P i).Rainbow) {r ε : ℝ}
    (hr : 0 < r) (hr3 : r ≤ 1/3)
    (hP : ∀ i, ((P i).clone (g i)).HasMinCodegree ((1-r)*Fintype.card (X i)))
    (hn : ∀ i, 1 < Fintype.card (X i)) (herr : ∀ i, error (Fin 1) (X i) ≤ ε)
    (herror : 8*ε^2/(8*r) ≤ 8*r) (i : I) (a : Fin 3 → V i)
    (ha : ∀ l, 8*r <
      mass (piWeight (fun j : {j : I // j ≠ i} => uniformWeight (X j.val)))
        (guardedSection U g i (a l))) : a ∉ (P i).tuples := by
  intro ht
  let S (l : Fin 3) := guardedSection U g i (a l)
  have hcross : ∀ x ∈ S 0, ∀ y ∈ S 1, ∀ z ∈ S 2,
      ![x,y,z] ∉ (pi (fun j : {j : I // j ≠ i} => (P j.val).clone (g j.val))).tuples := by
    intro x hx y hy z hz he
    apply hU.no_guarded_section_tuple g i a ht ![x,y,z] _ he
    intro l
    fin_cases l
    · exact hx
    · exact hy
    · exact hz
  have hh := directedProduct_cross_three
    (fun j : {j : I // j ≠ i} => (P j.val).clone (g j.val))
    (fun j => (hR j.val).clone (g j.val)) hr hr3 (fun j => hP j.val)
    (fun j => hn j.val) (fun j => herr j.val) (S 0) (S 1) (S 2)
    (by linarith only [hr] : 6*r < 8*r) (ha 0).le (ha 1).le hcross
  exact (not_le_of_gt (ha 2)) (hh.trans herror)

end SingletonTransfer.Palette
