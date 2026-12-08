module

public import SingletonTransfer.Constructions.F5
public import Mathlib.Data.Finset.Card

/-!
# Cancellative triple systems and the concrete forbidden pair

The standard set-union cancellation property is proved equivalent to
forbidding injective copies of F₅ and K₄⁻. It is also exactly homomorphism
freeness for F₅, connecting the ordinary finite problem to proved removal
and homomorphism-free cleanup tools.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.KGraph

open Constructions
attribute [local instance] Classical.propDecidable

universe u
variable {k : ℕ} {V : Type u} [DecidableEq V]

/-- Standard cancellation of the union with a third edge. -/
def Cancellative (G : KGraph k V) : Prop :=
  ∀ A ∈ G.edges, ∀ B ∈ G.edges, ∀ C ∈ G.edges, A ∪ B = A ∪ C → B = C

private theorem triple_union_collision (A B C : Finset V)
    (hA : A.card = 3) (hB : B.card = 3) (hC : C.card = 3)
    (hunion : A ∪ B = A ∪ C) (hne : B ≠ C) :
    ∃ a b c d e : V, B = {a, b, c} ∧ C = {a, b, d} ∧ A = {c, d, e} := by
  have hd : (B \ C).card = (C \ B).card := Finset.card_sdiff_comm (hB.trans hC.symm)
  have hdis : Disjoint (B \ C) (C \ B) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mp hy).1
  have hsub : (B \ C) ∪ (C \ B) ⊆ A := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨hxB, hxC⟩ := Finset.mem_sdiff.mp hx
      have hxAC : x ∈ A ∪ C := hunion ▸ Finset.mem_union_right A hxB
      exact (Finset.mem_union.mp hxAC).resolve_right hxC
    · obtain ⟨hxC, hxB⟩ := Finset.mem_sdiff.mp hx
      have hxAB : x ∈ A ∪ B := hunion.symm ▸ Finset.mem_union_right A hxC
      exact (Finset.mem_union.mp hxAB).resolve_right hxB
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdis, hA] at hc
  have hpos : 0 < (B \ C).card := by
    apply Finset.card_pos.mpr
    by_contra hn
    have hz : B \ C = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    have hBC : B ⊆ C := Finset.sdiff_eq_empty_iff_subset.mp hz
    exact hne (Finset.eq_of_subset_of_card_le hBC (by omega))
  have hc1 : (B \ C).card = 1 := by omega
  have hd1 : (C \ B).card = 1 := by omega
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hc1
  obtain ⟨d, hd⟩ := Finset.card_eq_one.mp hd1
  have hi : (B ∩ C).card = 2 := by
    have h := Finset.card_sdiff_add_card_inter B C
    omega
  obtain ⟨a, b, _, hab⟩ := Finset.card_eq_two.mp hi
  have heB : B = {a, b, c} := by
    calc
      B = (B \ C) ∪ (B ∩ C) := (Finset.sdiff_union_inter B C).symm
      _ = {a, b, c} := by rw [hc, hab]; ext x; simp; tauto
  have heC : C = {a, b, d} := by
    calc
      C = (C \ B) ∪ (C ∩ B) := (Finset.sdiff_union_inter C B).symm
      _ = {a, b, d} := by rw [hd, Finset.inter_comm C B, hab]; ext x; simp; tauto
  have hcB : c ∈ B \ C := by rw [hc]; simp
  have hdC : d ∈ C \ B := by rw [hd]; simp
  have hcd : c ≠ d := by
    intro heq
    exact (Finset.mem_sdiff.mp hcB).2 (heq ▸ (Finset.mem_sdiff.mp hdC).1)
  have hp : ({c, d} : Finset V) ⊆ A := by
    intro x hx
    apply hsub
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Finset.mem_union_left _ hcB
    · have hx' : x = d := Finset.mem_singleton.mp hx
      subst x
      exact Finset.mem_union_right _ hdC
  have he1 : (A \ {c, d}).card = 1 := by
    have h := Finset.card_sdiff_add_card_eq_card hp
    rw [Finset.card_pair hcd, hA] at h
    omega
  obtain ⟨e, he⟩ := Finset.card_eq_one.mp he1
  refine ⟨a, b, c, d, e, heB, heC, ?_⟩
  calc
    A = (A \ {c, d}) ∪ {c, d} := (Finset.sdiff_union_of_subset hp).symm
    _ = {c, d, e} := by rw [he]; ext x; simp; tauto

/-- The standard cancellation property forbids every F₅ homomorphism,
including the K₄⁻ collapse. -/
theorem Cancellative.homFree_f5 {G : KGraph 3 V} (hG : G.Cancellative) :
    G.HomFree f5 := by
  rintro ⟨f⟩
  obtain ⟨h0, h1, h2⟩ := f5_hom_edges f
  have he := hG _ h2 _ h0 _ h1 (by ext x; simp; tauto)
  have hc : f 2 ∈ ({f 0, f 1, f 3} : Finset V) := he ▸ (by simp)
  have d0 := Finset.card_triple_eq_three_iff.mp (G.uniform _ h0)
  have d2 := Finset.card_triple_eq_three_iff.mp (G.uniform _ h2)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with hc | hc | hc
  · exact d0.2.1 hc.symm
  · exact d0.2.2 hc.symm
  · exact d2.1 hc

/-- Any failed set-union cancellation supplies an actual F₅ homomorphism. -/
theorem cancellative_of_homFree_f5 {G : KGraph 3 V} (hG : G.HomFree f5) :
    G.Cancellative := by
  intro A hA B hB C hC he
  by_contra hne
  obtain ⟨a, b, c, d, e, rfl, rfl, rfl⟩ :=
    triple_union_collision A B C (G.uniform _ hA) (G.uniform _ hB) (G.uniform _ hC) he hne
  exact hG ⟨f5HomOfEdges G a b c d e hB hC hA⟩

theorem cancellative_iff_homFree_f5 (G : KGraph 3 V) :
    G.Cancellative ↔ G.HomFree f5 := ⟨Cancellative.homFree_f5, cancellative_of_homFree_f5⟩

/-- Exact forbidden-subgraph characterization, with injective copies. -/
theorem cancellative_iff_free_f5_and_k4Minus (G : KGraph 3 V) :
    G.Cancellative ↔ G.Free f5 ∧ G.Free k4Minus :=
  (cancellative_iff_homFree_f5 G).trans (homFree_f5_iff_free_pair G)

end SingletonTransfer.KGraph
