module

public import SingletonTransfer.Hypergraph.Basic
public import Aesop
public import Mathlib.Data.Fintype.Prod

/-! A finite, symmetric, irreflexive ternary relation defines an unordered three-graph. -/

@[expose] public section

namespace SingletonTransfer.ThreeGraph

universe u
variable {V : Type u} [DecidableEq V] [Fintype V]

def ofRelation (R : V → V → V → Prop) [DecidablePred fun t : V × V × V => R t.1 t.2.1 t.2.2]
    (hd : ∀ {x y z}, R x y z → x ≠ y ∧ x ≠ z ∧ y ≠ z) : ThreeGraph V where
  edges := (Finset.univ.filter (fun t : V × V × V => R t.1 t.2.1 t.2.2)).image
    (fun t => {t.1, t.2.1, t.2.2})
  uniform := by
    intro e he
    obtain ⟨⟨x,y,z⟩, ht, rfl⟩ := Finset.mem_image.mp he
    exact Finset.card_triple_eq_three_iff.mpr (hd (Finset.mem_filter.mp ht).2)

theorem edge_ofRelation_iff (R : V → V → V → Prop)
    [DecidablePred fun t : V × V × V => R t.1 t.2.1 t.2.2]
    (hd : ∀ {x y z}, R x y z → x ≠ y ∧ x ≠ z ∧ y ≠ z)
    (hs : ∀ x y z, R x y z ↔ R y x z)
    (hr : ∀ x y z, R x y z ↔ R y z x)
    (x y z : V) : (ofRelation R hd).Edge x y z ↔ R x y z := by
  constructor
  · intro he
    have hdistinct := edge_distinct he
    simp only [Edge, ofRelation] at he
    obtain ⟨⟨a,b,c⟩, ht, heq⟩ := Finset.mem_image.mp he
    have habc : R a b c := (Finset.mem_filter.mp ht).2
    have hbac := (hs a b c).mp habc
    have hbca := (hr a b c).mp habc
    have hcab := (hr b c a).mp hbca
    have hacb := (hs c a b).mp hcab
    have hcba := (hr a c b).mp hacb
    have hx : x = a ∨ x = b ∨ x = c := by
      have hx : x ∈ ({a,b,c} : Finset V) := by rw [heq]; simp
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hx
    have hy : y = a ∨ y = b ∨ y = c := by
      have hy : y ∈ ({a,b,c} : Finset V) := by rw [heq]; simp
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hy
    have hz : z = a ∨ z = b ∨ z = c := by
      have hz : z ∈ ({a,b,c} : Finset V) := by rw [heq]; simp
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hz
    rcases hx with rfl | rfl | rfl <;>
      rcases hy with rfl | rfl | rfl <;>
      rcases hz with rfl | rfl | rfl <;>
      first | assumption | exact False.elim (hdistinct.1 rfl) |
        exact False.elim (hdistinct.2.1 rfl) | exact False.elim (hdistinct.2.2 rfl)
  · intro h
    simp only [Edge, ofRelation]
    apply Finset.mem_image.mpr
    exact ⟨(x,y,z), Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩

end SingletonTransfer.ThreeGraph
