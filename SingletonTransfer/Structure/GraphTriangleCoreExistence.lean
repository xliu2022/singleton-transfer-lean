module

public import SingletonTransfer.Structure.GraphTriangleCore

/-! # Existence of the three-part core from the actual minimum degree -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure

open SimpleGraph

universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj]

theorem triangleCoreAt_degree_lower_nat (a b : V) :
    G.degree a + G.degree b ≤ Fintype.card V + (triangleCoreAt G a b).card := by
  have hu := Finset.card_union_add_card_inter (G.neighborFinset a) (G.neighborFinset b)
  have hn := Finset.card_le_univ (G.neighborFinset a ∪ G.neighborFinset b)
  change _ + (triangleCoreAt G a b).card = _ at hu
  simp only [G.card_neighborFinset_eq_degree] at hu
  omega

/-- Any nonempty finite graph of minimum degree greater than half its order
contains an actual triangle, by intersection of the two endpoint neighbourhoods. -/
theorem exists_triangle_of_half_lt_degree (hN : 0 < Fintype.card V)
    (hdeg : ∀ v, (Fintype.card V : ℝ) / 2 < G.degree v) :
    ∃ a b c, G.Adj a b ∧ G.Adj a c ∧ G.Adj b c := by
  let : Nonempty V := Fintype.card_pos_iff.mp hN
  let a : V := Classical.arbitrary V
  have hNreal : (0 : ℝ) < Fintype.card V := by exact_mod_cast hN
  have ha : 0 < G.degree a := by
    have h := hdeg a
    exact_mod_cast (show (0 : ℝ) < G.degree a by linarith)
  obtain ⟨b, hab⟩ := (G.degree_pos_iff_exists_adj a).mp ha
  have hsum : Fintype.card V < G.degree a + G.degree b := by
    have ha := hdeg a
    have hb := hdeg b
    exact_mod_cast (show (Fintype.card V : ℝ) < (G.degree a : ℝ) + G.degree b by linarith)
  have hc : 0 < (triangleCoreAt G a b).card := by
    have hh := triangleCoreAt_degree_lower_nat G a b
    omega
  obtain ⟨c, hc⟩ := Finset.card_pos.mp hc
  rw [mem_triangleCoreAt] at hc
  exact ⟨a, b, c, hab, hc.1, hc.2⟩

theorem exists_triangle_of_degree_lower_bound (hN : 0 < Fintype.card V) {ε : ℝ}
    (hε : ε < 1 / 6)
    (hdeg : ∀ v, ((2 : ℝ) / 3 - ε) * Fintype.card V ≤ G.degree v) :
    ∃ a b c, G.Adj a b ∧ G.Adj a c ∧ G.Adj b c := by
  apply exists_triangle_of_half_lt_degree G hN
  intro v
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast hN
  have h := hdeg v
  have hgap : 0 < (1 / 6 - ε) * (Fintype.card V : ℝ) :=
    mul_pos (sub_pos.mpr hε) hn
  nlinarith

/-- High minimum degree supplies a triangle and all three independent,
disjoint parts, with the explicit uncovered-vertex error. -/
theorem exists_triangleCore_of_degree_lower_bound (h4 : G.CliqueFree 4)
    (hN : 0 < Fintype.card V) {ε : ℝ} (hε : ε < 1 / 6)
    (hdeg : ∀ v, ((2 : ℝ) / 3 - ε) * Fintype.card V ≤ G.degree v) :
    ∃ a b c,
      (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c) ∧
      G.IsIndepSet (triangleCoreAt G b c) ∧
      G.IsIndepSet (triangleCoreAt G a c) ∧
      G.IsIndepSet (triangleCoreAt G a b) ∧
      (Disjoint (triangleCoreAt G b c) (triangleCoreAt G a c) ∧
        Disjoint (triangleCoreAt G b c) (triangleCoreAt G a b) ∧
        Disjoint (triangleCoreAt G a c) (triangleCoreAt G a b)) ∧
      (1 - 3 * ε) * Fintype.card V ≤
        ((triangleCoreAt G b c ∪ triangleCoreAt G a c ∪ triangleCoreAt G a b).card : ℝ) := by
  obtain ⟨a, b, c, hab, hac, hbc⟩ := exists_triangle_of_degree_lower_bound G hN hε hdeg
  exact ⟨a, b, c, ⟨hab, hac, hbc⟩,
    k4Free_triangleCoreAt_independent G h4 hbc,
    k4Free_triangleCoreAt_independent G h4 hac,
    k4Free_triangleCoreAt_independent G h4 hab,
    k4Free_triangleCoreAt_pairwise G h4 hab hac hbc,
    triangleCore_coverage G h4 hab hac hbc hdeg⟩

theorem exists_triangleCore_of_minDegree (h4 : G.CliqueFree 4)
    (hN : 0 < Fintype.card V) {ε : ℝ} (hε : ε < 1 / 6)
    (hdeg : ((2 : ℝ) / 3 - ε) * Fintype.card V ≤ G.minDegree) :
    ∃ a b c,
      (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c) ∧
      G.IsIndepSet (triangleCoreAt G b c) ∧
      G.IsIndepSet (triangleCoreAt G a c) ∧
      G.IsIndepSet (triangleCoreAt G a b) ∧
      (Disjoint (triangleCoreAt G b c) (triangleCoreAt G a c) ∧
        Disjoint (triangleCoreAt G b c) (triangleCoreAt G a b) ∧
        Disjoint (triangleCoreAt G a c) (triangleCoreAt G a b)) ∧
      (1 - 3 * ε) * Fintype.card V ≤
        ((triangleCoreAt G b c ∪ triangleCoreAt G a c ∪ triangleCoreAt G a b).card : ℝ) := by
  apply exists_triangleCore_of_degree_lower_bound G h4 hN hε
  intro v
  exact hdeg.trans (by exact_mod_cast G.minDegree_le_degree v)

end SingletonTransfer.Structure
