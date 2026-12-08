module

public import SingletonTransfer.Structure.GraphTriangleCore

/-! # Exact deletion counts for actual induced finite simple graphs -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure

open SimpleGraph
open scoped BigOperators

universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Every removed edge is incident to a removed vertex. -/
theorem edgeFinset_subset_induced_union_incidence (S : Finset V) :
    G.edgeFinset ⊆
      ((G.induce (S : Set V)).edgeFinset.map
          (Function.Embedding.subtype (· ∈ (S : Set V))).sym2Map) ∪
        (Finset.univ \ S).biUnion (fun v => G.incidenceFinset v) := by
  have hm : (G.induce (S : Set V)).edgeFinset.map
        (Function.Embedding.subtype (· ∈ (S : Set V))).sym2Map = G.edgeFinset ∩ S.sym2 := by
    apply Finset.coe_injective
    have h := congrArg (fun t : Finset (Sym2 V) => (t : Set (Sym2 V)))
      (G.map_edgeFinset_induce (s := (S : Set V)))
    simpa only [Finset.coe_map, coe_edgeFinset, Finset.coe_inter, Finset.coe_sym2,
      Set.coe_toFinset] using h
  rw [hm]
  intro e he
  by_cases hS : e ∈ S.sym2
  · apply Finset.mem_union_left
    exact Finset.mem_inter.mpr ⟨he, hS⟩
  · rw [Finset.mem_sym2_iff] at hS
    push Not at hS
    obtain ⟨x, hx, hxS⟩ := hS
    apply Finset.mem_union_right
    apply Finset.mem_biUnion.mpr
    refine ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxS⟩, ?_⟩
    exact mem_incidenceFinset.mpr ⟨G.mem_edgeFinset.mp he, hx⟩

/-- The number of deleted edges is bounded by the sum of the original
degrees of the deleted vertices. Internal deleted edges may be counted twice. -/
theorem card_edgeFinset_le_induced_add_deleted_degrees (S : Finset V) :
    G.edgeFinset.card ≤ (G.induce (S : Set V)).edgeFinset.card +
      ∑ v ∈ Finset.univ \ S, G.degree v := by
  have h₁ := (Finset.card_le_card (edgeFinset_subset_induced_union_incidence G S)).trans
    (Finset.card_union_le _ _)
  have h₂ : ((Finset.univ \ S).biUnion (fun v => G.incidenceFinset v)).card ≤
      ∑ v ∈ Finset.univ \ S, (G.incidenceFinset v).card := Finset.card_biUnion_le
  rw [Finset.card_map] at h₁
  simp only [G.card_incidenceFinset_eq_degree] at h₂
  omega

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem k4Free_induce_finset (h4 : G.CliqueFree 4) (S : Finset V) :
    (G.induce (S : Set V)).CliqueFree 4 :=
  h4.comap (SimpleGraph.Embedding.induce (G := G) (S : Set V)).isContained

theorem k4Free_card_edgeFinset_le_remaining_square_add_deleted_degrees
    (h4 : G.CliqueFree 4) (S : Finset V) :
    (G.edgeFinset.card : ℝ) ≤ (S.card : ℝ) ^ 2 / 3 +
      ∑ v ∈ Finset.univ \ S, (G.degree v : ℝ) := by
  have h₁ : (G.edgeFinset.card : ℝ) ≤ (G.induce (S : Set V)).edgeFinset.card +
      ∑ v ∈ Finset.univ \ S, (G.degree v : ℝ) := by
    exact_mod_cast card_edgeFinset_le_induced_add_deleted_degrees G S
  have h₂ := k4Free_card_edgeFinset_le_real (G.induce (S : Set V)) (k4Free_induce_finset G h4 S)
  have hs : Fintype.card (S : Set V) = S.card := Fintype.card_of_subtype S (fun _ => Iff.rfl)
  rw [hs] at h₂
  linarith

/-- Restriction can remove at most one neighbour per deleted vertex. -/
theorem degree_le_induced_degree_add_deleted (S : Finset V) (v : (S : Set V)) :
    G.degree v.val ≤ (G.induce (S : Set V)).degree v + (Finset.univ \ S).card := by
  have he : (G.induce (S : Set V)).degree v = (G.neighborFinset v.val ∩ S).card := by
    have hm := G.map_neighborFinset_induce (s := (S : Set V)) v
    have hc := congrArg Finset.card hm
    simpa only [Finset.card_map, card_neighborFinset_eq_degree,
      ← card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card, Finset.toFinset_coe] using hc
  have hc := Finset.card_inter_add_card_sdiff (G.neighborFinset v.val) S
  have hs : (G.neighborFinset v.val \ S).card ≤ (Finset.univ \ S).card := by
    apply Finset.card_le_card
    intro x hx
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, (Finset.mem_sdiff.mp hx).2⟩
  rw [G.card_neighborFinset_eq_degree] at hc
  omega

end SingletonTransfer.Structure
