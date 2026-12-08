module

public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
public import Mathlib.Tactic

/-!
# The three independent common-neighbour cores of a K₄-free graph

The graph and all three parts are actual finite objects.  A triangle in a
K₄-free graph determines three pairwise disjoint independent sets. Their
union has size at least the sum of the triangle's degrees minus the order.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure

open SimpleGraph

universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The vertices adjacent to both specified vertices. -/
def triangleCoreAt (a b : V) : Finset V := G.neighborFinset a ∩ G.neighborFinset b

@[simp] theorem mem_triangleCoreAt (a b x : V) :
    x ∈ triangleCoreAt G a b ↔ G.Adj a x ∧ G.Adj b x := by
  simp only [triangleCoreAt, Finset.mem_inter, G.mem_neighborFinset]

theorem triangleCoreAt_comm (a b : V) : triangleCoreAt G a b = triangleCoreAt G b a :=
  Finset.inter_comm _ _

omit [Fintype V] [DecidableRel G.Adj] in
theorem k4Free_not_adj_triangle (h4 : G.CliqueFree 4) {a b c x : V}
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c)
    (hax : G.Adj a x) (hbx : G.Adj b x) (hcx : G.Adj c x) : False := by
  have ht : G.IsNClique 3 {a, b, c} := is3Clique_triple_iff.mpr ⟨hab, hac, hbc⟩
  apply h4 (insert x {a, b, c})
  exact ht.insert (by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact hax.symm
    · exact hbx.symm
    · exact hcx.symm)

theorem k4Free_triangleCoreAt_not_adj (h4 : G.CliqueFree 4) {a b x y : V}
    (hab : G.Adj a b) (hx : x ∈ triangleCoreAt G a b)
    (hy : y ∈ triangleCoreAt G a b) : ¬ G.Adj x y := by
  intro hxy
  rw [mem_triangleCoreAt] at hx hy
  exact k4Free_not_adj_triangle G h4 hab hx.1 hx.2 hy.1 hy.2 hxy

theorem k4Free_triangleCoreAt_independent (h4 : G.CliqueFree 4) {a b : V}
    (hab : G.Adj a b) : G.IsIndepSet (triangleCoreAt G a b) := by
  rw [isIndepSet_iff]
  intro x hx y hy _hxy
  exact k4Free_triangleCoreAt_not_adj G h4 hab hx hy

theorem k4Free_triangleCoreAt_disjoint (h4 : G.CliqueFree 4) {a b c : V}
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) :
    Disjoint (triangleCoreAt G b c) (triangleCoreAt G a c) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  rw [mem_triangleCoreAt] at hx hy
  exact k4Free_not_adj_triangle G h4 hab hac hbc hy.1 hx.1 hx.2

theorem k4Free_triangleCoreAt_pairwise (h4 : G.CliqueFree 4) {a b c : V}
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) :
    Disjoint (triangleCoreAt G b c) (triangleCoreAt G a c) ∧
    Disjoint (triangleCoreAt G b c) (triangleCoreAt G a b) ∧
    Disjoint (triangleCoreAt G a c) (triangleCoreAt G a b) := by
  refine ⟨k4Free_triangleCoreAt_disjoint G h4 hab hac hbc, ?_, ?_⟩
  · simpa only [triangleCoreAt_comm G c b] using
      k4Free_triangleCoreAt_disjoint G h4 hac hab hbc.symm
  · simpa only [triangleCoreAt_comm G a c, triangleCoreAt_comm G a b] using
      k4Free_triangleCoreAt_disjoint G h4 hbc hab.symm hac.symm

/-- Exact incidence counting around a triangle, with no regularity assumption. -/
theorem triangleCore_coverage_nat (h4 : G.CliqueFree 4) {a b c : V}
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) :
    G.degree a + G.degree b + G.degree c ≤ Fintype.card V +
      (triangleCoreAt G b c ∪ triangleCoreAt G a c ∪ triangleCoreAt G a b).card := by
  obtain ⟨hd₁, hd₂, hd₃⟩ := k4Free_triangleCoreAt_pairwise G h4 hab hac hbc
  have hu := Finset.card_union_add_card_inter (G.neighborFinset a) (G.neighborFinset b)
  have hv := Finset.card_union_add_card_inter
    (G.neighborFinset a ∪ G.neighborFinset b) (G.neighborFinset c)
  have ht : ((G.neighborFinset a ∪ G.neighborFinset b) ∩ G.neighborFinset c).card =
      (triangleCoreAt G a c).card + (triangleCoreAt G b c).card := by
    rw [Finset.union_inter_distrib_right]
    exact Finset.card_union_of_disjoint hd₁.symm
  rw [ht] at hv
  have hc : (triangleCoreAt G b c ∪ triangleCoreAt G a c ∪ triangleCoreAt G a b).card =
      (triangleCoreAt G b c).card + (triangleCoreAt G a c).card +
        (triangleCoreAt G a b).card := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd₂, hd₃⟩),
      Finset.card_union_of_disjoint hd₁]
  have hn := Finset.card_le_univ
    (G.neighborFinset a ∪ G.neighborFinset b ∪ G.neighborFinset c)
  change _ + (triangleCoreAt G a b).card = _ at hu
  simp only [G.card_neighborFinset_eq_degree] at hu hv
  omega

/-- A minimum degree of `(2/3 - ε)n` leaves at most `3εn` vertices
outside the three genuine independent core parts. -/
theorem triangleCore_coverage (h4 : G.CliqueFree 4) {a b c : V}
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) {ε : ℝ}
    (hdeg : ∀ v, ((2 : ℝ) / 3 - ε) * Fintype.card V ≤ G.degree v) :
    (1 - 3 * ε) * Fintype.card V ≤
      ((triangleCoreAt G b c ∪ triangleCoreAt G a c ∪ triangleCoreAt G a b).card : ℝ) := by
  have hn : (G.degree a : ℝ) + G.degree b + G.degree c ≤ (Fintype.card V : ℝ) +
      (triangleCoreAt G b c ∪ triangleCoreAt G a c ∪ triangleCoreAt G a b).card := by
    exact_mod_cast triangleCore_coverage_nat G h4 hab hac hbc
  have ha := hdeg a
  have hb := hdeg b
  have hc := hdeg c
  nlinarith

omit [DecidableEq V] in
/-- The exact integral Turán bound, specialized to K₄-free graphs. -/
theorem k4Free_card_edgeFinset_le (h4 : G.CliqueFree 4) :
    G.edgeFinset.card ≤ Fintype.card V ^ 2 / 3 := by
  simpa only [turanNumber_three] using h4.card_edgeFinset_le (r := 3)

omit [DecidableEq V] in
theorem k4Free_card_edgeFinset_le_real (h4 : G.CliqueFree 4) :
    (G.edgeFinset.card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 3 := by
  have hn : 3 * G.edgeFinset.card ≤ Fintype.card V ^ 2 := by
    calc
      3 * G.edgeFinset.card ≤ 3 * (Fintype.card V ^ 2 / 3) :=
        Nat.mul_le_mul_left 3 (k4Free_card_edgeFinset_le G h4)
      _ ≤ _ := Nat.mul_div_le _ _
  have hr : (3 : ℝ) * G.edgeFinset.card ≤ (Fintype.card V : ℝ) ^ 2 := by
    exact_mod_cast hn
  linarith

end SingletonTransfer.Structure
