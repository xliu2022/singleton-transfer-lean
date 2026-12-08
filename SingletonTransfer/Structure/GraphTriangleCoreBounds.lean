module

public import SingletonTransfer.Structure.GraphTriangleCoreExistence

/-!
# Quantitative sizes and missing-neighbour bounds for the triangle core

These are finite counting inequalities. In particular, every core vertex
has at most `3 ε n` non-neighbours outside its own independent part.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure

open SimpleGraph

universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj]

theorem triangleCoreAt_card_lower (a b : V) {ε : ℝ}
    (hdeg : ∀ v, ((2 : ℝ) / 3 - ε) * Fintype.card V ≤ G.degree v) :
    (1 / 3 - 2 * ε) * Fintype.card V ≤ ((triangleCoreAt G a b).card : ℝ) := by
  have hn : (G.degree a : ℝ) + G.degree b ≤ (Fintype.card V : ℝ) +
      (triangleCoreAt G a b).card := by
    exact_mod_cast triangleCoreAt_degree_lower_nat G a b
  have ha := hdeg a
  have hb := hdeg b
  nlinarith

theorem triangleCoreAt_disjoint_anchor_neighbors (h4 : G.CliqueFree 4) {a b c : V}
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) :
    Disjoint (G.neighborFinset a) (triangleCoreAt G b c) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  rw [G.mem_neighborFinset] at hx
  rw [mem_triangleCoreAt] at hy
  exact k4Free_not_adj_triangle G h4 hab hac hbc hx hy.1 hy.2

theorem triangleCoreAt_card_add_degree_le (h4 : G.CliqueFree 4) {a b c : V}
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) :
    G.degree a + (triangleCoreAt G b c).card ≤ Fintype.card V := by
  have h := Finset.card_le_univ (G.neighborFinset a ∪ triangleCoreAt G b c)
  rw [Finset.card_union_of_disjoint
    (triangleCoreAt_disjoint_anchor_neighbors G h4 hab hac hbc),
    G.card_neighborFinset_eq_degree] at h
  exact h

theorem triangleCoreAt_card_upper (h4 : G.CliqueFree 4) {a b c : V}
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) {ε : ℝ}
    (hdeg : ∀ v, ((2 : ℝ) / 3 - ε) * Fintype.card V ≤ G.degree v) :
    ((triangleCoreAt G b c).card : ℝ) ≤ (1 / 3 + ε) * Fintype.card V := by
  have hn : (G.degree a : ℝ) + (triangleCoreAt G b c).card ≤ Fintype.card V := by
    exact_mod_cast triangleCoreAt_card_add_degree_le G h4 hab hac hbc
  have ha := hdeg a
  nlinarith

/-- Uniform near-completeness outside the vertex's own independent core. -/
theorem triangleCoreAt_few_external_nonNeighbors (h4 : G.CliqueFree 4) {b c v : V}
    (hbc : G.Adj b c) (hv : v ∈ triangleCoreAt G b c) {ε : ℝ}
    (hdeg : ∀ x, ((2 : ℝ) / 3 - ε) * Fintype.card V ≤ G.degree x) :
    ((Finset.univ \ (G.neighborFinset v ∪ triangleCoreAt G b c)).card : ℝ) ≤
      3 * ε * Fintype.card V := by
  have hd : Disjoint (G.neighborFinset v) (triangleCoreAt G b c) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact k4Free_triangleCoreAt_not_adj G h4 hbc hv hy ((G.mem_neighborFinset v x).mp hx)
  have hc := Finset.card_sdiff_add_card_eq_card
    (Finset.subset_univ (G.neighborFinset v ∪ triangleCoreAt G b c))
  rw [Finset.card_union_of_disjoint hd, G.card_neighborFinset_eq_degree,
    Finset.card_univ] at hc
  have hr : ((Finset.univ \ (G.neighborFinset v ∪ triangleCoreAt G b c)).card : ℝ) +
      ((G.degree v : ℝ) + (triangleCoreAt G b c).card) = Fintype.card V := by
    exact_mod_cast hc
  have hpart := triangleCoreAt_card_lower G b c hdeg
  have hvertex := hdeg v
  nlinarith

theorem triangleCoreAt_few_nonNeighbors_in_disjoint_set (h4 : G.CliqueFree 4) {b c v : V}
    (hbc : G.Adj b c) (hv : v ∈ triangleCoreAt G b c) {T : Finset V}
    (hT : Disjoint T (triangleCoreAt G b c)) {ε : ℝ}
    (hdeg : ∀ x, ((2 : ℝ) / 3 - ε) * Fintype.card V ≤ G.degree x) :
    ((T \ G.neighborFinset v).card : ℝ) ≤ 3 * ε * Fintype.card V := by
  have hsub : T \ G.neighborFinset v ⊆
      Finset.univ \ (G.neighborFinset v ∪ triangleCoreAt G b c) := by
    intro x hx
    rcases Finset.mem_sdiff.mp hx with ⟨hxT, hxn⟩
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_univ x, ?_⟩
    intro h
    rcases Finset.mem_union.mp h with h | h
    · exact hxn h
    · exact Finset.disjoint_left.mp hT hxT h
  have hc : ((T \ G.neighborFinset v).card : ℝ) ≤
      ((Finset.univ \ (G.neighborFinset v ∪ triangleCoreAt G b c)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  exact hc.trans (triangleCoreAt_few_external_nonNeighbors G h4 hbc hv hdeg)

theorem triangleCore_uncovered_card_le (h4 : G.CliqueFree 4) {a b c : V}
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) {ε : ℝ}
    (hdeg : ∀ v, ((2 : ℝ) / 3 - ε) * Fintype.card V ≤ G.degree v) :
    ((Finset.univ \ (triangleCoreAt G b c ∪ triangleCoreAt G a c ∪
        triangleCoreAt G a b)).card : ℝ) ≤ 3 * ε * Fintype.card V := by
  have hc := Finset.card_sdiff_add_card_eq_card
    (Finset.subset_univ (triangleCoreAt G b c ∪ triangleCoreAt G a c ∪ triangleCoreAt G a b))
  rw [Finset.card_univ] at hc
  have hr : ((Finset.univ \ (triangleCoreAt G b c ∪ triangleCoreAt G a c ∪
        triangleCoreAt G a b)).card : ℝ) +
      (triangleCoreAt G b c ∪ triangleCoreAt G a c ∪ triangleCoreAt G a b).card =
        Fintype.card V := by exact_mod_cast hc
  have hcov := triangleCore_coverage G h4 hab hac hbc hdeg
  nlinarith

end SingletonTransfer.Structure
