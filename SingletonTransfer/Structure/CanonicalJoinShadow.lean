module

public import SingletonTransfer.Structure.JoinPairGap

/-!
# The actual two-shadow of a finite canonical join

The two-shadow consists of the two-element subsets contained in an actual
edge. With at least `r` nonempty root classes, every pair except a pair in
one root class has an actual edge completion. For triples this needs only
three nonempty root classes, exactly as in the closing manuscript paragraph.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.KGraph

open scoped BigOperators
attribute [local instance] Classical.propDecidable

universe u v w
variable {k : ℕ} {V : Type u} [DecidableEq V]

/-- The genuine two-shadow, whose edges are pairs contained in some edge. -/
def shadowTwo (G : KGraph k V) : KGraph 2 V where
  edges := G.edges.biUnion (fun e => e.powersetCard 2)
  uniform := by
    intro s hs
    obtain ⟨e, _, hs⟩ := Finset.mem_biUnion.mp hs
    exact (Finset.mem_powersetCard.mp hs).2

@[simp] theorem mem_shadowTwo (G : KGraph k V) (s : Finset V) :
    s ∈ G.shadowTwo.edges ↔ s.card = 2 ∧ ∃ e ∈ G.edges, s ⊆ e := by
  simp only [shadowTwo, Finset.mem_biUnion, Finset.mem_powersetCard]
  tauto

@[simp] theorem mem_shadowTwo_pair (G : KGraph k V) (x y : V) :
    {x, y} ∈ G.shadowTwo.edges ↔ 0 < pairCodegree G x y := by
  rw [pairCodegree, Finset.card_pos, mem_shadowTwo]
  constructor
  · rintro ⟨hcard, e, he, hsub⟩
    refine ⟨e, (mem_pairEdges G x y e).mpr ⟨he, hsub (by simp), hsub (by simp), ?_⟩⟩
    intro heq
    simp [heq] at hcard
  · rintro ⟨e, he⟩
    obtain ⟨he, hx, hy, hxy⟩ := (mem_pairEdges G x y e).mp he
    exact ⟨by simp [hxy], e, he, (by simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]; exact ⟨hx, hy⟩)⟩

/-- In a graph, pair degree is the edge indicator of the pair. -/
theorem pairCodegree_two (G : KGraph 2 V) (x y : V) :
    pairCodegree G x y = if {x, y} ∈ G.edges then 1 else 0 := by
  have he : pairEdges G x y = if {x, y} ∈ G.edges then {{x, y}} else ∅ := by
    ext e
    by_cases hxy : {x, y} ∈ G.edges
    · simp only [ite_eq_left hxy, Finset.mem_singleton]
      constructor
      · intro he
        obtain ⟨he, hx, hy, hne⟩ := (mem_pairEdges G x y e).mp he
        exact (Finset.eq_of_subset_of_card_le ((by simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]; exact ⟨hx, hy⟩))
          (by simp only [G.uniform e he, Finset.card_pair hne, le_refl])).symm
      · rintro rfl
        apply (mem_pairEdges G x y _).mpr
        refine ⟨hxy, by simp, by simp, ?_⟩
        intro h
        have hc := G.uniform {x, y} hxy
        simp [h] at hc
    · simp only [ite_eq_right hxy, Finset.notMem_empty, iff_false]
      intro he
      obtain ⟨he, hx, hy, hne⟩ := (mem_pairEdges G x y e).mp he
      have heq : {x, y} = e := Finset.eq_of_subset_of_card_le ((by simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]; exact ⟨hx, hy⟩))
        (by simp only [G.uniform e he, Finset.card_pair hne, le_refl])
      exact hxy (heq.symm ▸ he)
  rw [pairCodegree, he]
  split_ifs <;> simp

section Join
variable {m : ℕ} {D : Type u} {I : Type v} {R : I → Type w}
  [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I]
  [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)]

/-- The exact finite two-shadow of a canonical join. The data graph is
arbitrary, and may have no edges or vertices. -/
theorem mem_shadowTwo_canonicalJoin_pair (B : KGraph (m + 2) D)
    (hm : 0 < m) (hq : m + 2 ≤ Fintype.card I)
    (hR : ∀ i, 0 < Fintype.card (R i)) (x y : JoinVertex D R) :
    {x, y} ∈ (canonicalJoin B R).shadowTwo.edges ↔
      x ≠ y ∧ (joinRootLabel x = joinRootLabel y → joinRootLabel x = none) := by
  rw [mem_shadowTwo_pair]
  constructor
  · intro hpos
    have hxy : x ≠ y := by
      rintro rfl
      simp at hpos
    refine ⟨hxy, fun he => ?_⟩
    by_contra hroot
    rw [canonicalJoin_pairCodegree_zero B x y hxy he hroot] at hpos
    exact (Nat.lt_irrefl _) hpos
  · rintro ⟨hxy, hpair⟩
    have hlo := canonicalJoin_pairCodegree_lower B x y hxy hm hpair 1 (fun i => hR i)
    have hp : 0 < (Fintype.card I - 2).descFactorial m * 1 ^ m := by
      simpa using (Nat.descFactorial_pos.mpr (by omega : m ≤ Fintype.card I - 2))
    have hmul := hp.trans_le hlo
    by_contra hn
    have hz : pairCodegree (canonicalJoin B R) x y = 0 := by omega
    simp only [hz, mul_zero, Nat.lt_irrefl] at hmul

theorem mem_shadowTwo_canonicalJoin_triple_pair (B : KGraph 3 D)
    (hq : 3 ≤ Fintype.card I) (hR : ∀ i, 0 < Fintype.card (R i))
    (x y : JoinVertex D R) :
    {x, y} ∈ (canonicalJoin B R).shadowTwo.edges ↔
      x ≠ y ∧ (joinRootLabel x = joinRootLabel y → joinRootLabel x = none) :=
  mem_shadowTwo_canonicalJoin_pair B (by decide : 0 < 1) hq hR x y

/-- Changing the data graph does not change this genuine finite shadow. -/
theorem shadowTwo_canonicalJoin_independent_data (B C : KGraph (m + 2) D)
    (hm : 0 < m) (hq : m + 2 ≤ Fintype.card I)
    (hR : ∀ i, 0 < Fintype.card (R i)) :
    (canonicalJoin B R).shadowTwo = (canonicalJoin C R).shadowTwo := by
  apply KGraph.ext
  ext s
  by_cases hs : s.card = 2
  · obtain ⟨x, y, _, rfl⟩ := Finset.card_eq_two.mp hs
    rw [mem_shadowTwo_canonicalJoin_pair B hm hq hR,
      mem_shadowTwo_canonicalJoin_pair C hm hq hR]
  · simp only [mem_shadowTwo, hs, false_and]

end Join
end SingletonTransfer.KGraph
