module

public import SingletonTransfer.Structure.Cancellative
public import SingletonTransfer.Palette.OptimalSupport
public import SingletonTransfer.Palette.CoordinateDegreeSections
public import SingletonTransfer.Palette.SymmetricCoordinateDegree
public import SingletonTransfer.Hypergraph.Relabel

/-!
# Pair-covered cancellative supports are linear

A second completion of one pair would itself form a covered pair and hence
an F₅ homomorphism. Thus each distinct pair has exactly one completion.
Summing the actual conditional degrees then gives `1-sum(w_i^2)`.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.KGraph

open Palette Constructions
open scoped BigOperators
attribute [local instance] Classical.propDecidable

universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

omit [Fintype V] in
@[simp] theorem tupleEdge_vec_three (a b c : V) : tupleEdge ![a, b, c] = {a, b, c} := by
  ext x
  simp [mem_tupleEdge, Fin.exists_fin_succ, eq_comm]

omit [Fintype V] in
theorem triple_mem_rotate (G : KGraph 3 V) (a b c : V) :
    {a, b, c} ∈ G.edges ↔ {b, c, a} ∈ G.edges := by
  have he : ({a, b, c} : Finset V) = {b, c, a} := by ext x; simp; tauto
  rw [he]

/-- Coordinate zero is the genuine weighted link of its vertex. -/
theorem conditionalDegree_toPalette_three (G : KGraph 3 V) (w : V → ℝ) (x : V) :
    conditionalDegree G.toPalette w 0 x =
      ∑ y : V, ∑ z : V, if {x, y, z} ∈ G.edges then w y * w z else 0 := by
  rw [conditionalDegree_three_eq]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro z _
  have he : Fin.insertNth (0 : Fin 3) x ![y, z] = ![x, y, z] := by
    funext i
    fin_cases i <;> rfl
  simp only [he, mem_toPalette, tupleEdge_vec_three]

/-- Translate actual support coverage into an edge completion. -/
theorem exists_triple_of_pairCovered (G : KGraph 3 V)
    (hcover : PairCoveredOn G.toPalette Finset.univ) {x y : V} (hxy : x ≠ y) :
    ∃ z : V, {x, y, z} ∈ G.edges := by
  obtain ⟨t, ht, _, ⟨i, hi⟩, ⟨j, hj⟩⟩ :=
    hcover x (Finset.mem_univ _) y (Finset.mem_univ _) hxy
  let e := tupleEdge t
  have he : e ∈ G.edges := mem_toPalette.mp ht
  have hp : ({x, y} : Finset V) ⊆ e := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨mem_tupleEdge.mpr ⟨i, hi⟩, mem_tupleEdge.mpr ⟨j, hj⟩⟩
  have hc : (e \ {x, y}).card = 1 := by
    have h := Finset.card_sdiff_add_card_eq_card hp
    rw [Finset.card_pair hxy, G.uniform _ he] at h
    omega
  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hc
  refine ⟨z, ?_⟩
  have heq : e = {x, y, z} := by
    calc
      e = (e \ {x, y}) ∪ {x, y} := (Finset.sdiff_union_of_subset hp).symm
      _ = {x, y, z} := by rw [hz]; ext a; simp; tauto
  exact heq ▸ he

/-- On a pair-covered F₅-hom-free graph no pair has two completions. -/
theorem pair_completion_unique_of_homFree_f5 (G : KGraph 3 V)
    (hfree : G.HomFree f5) (hcover : PairCoveredOn G.toPalette Finset.univ)
    {a b c d : V} (habc : {a, b, c} ∈ G.edges) (habd : {a, b, d} ∈ G.edges) : c = d := by
  by_contra hcd
  obtain ⟨e, hcde⟩ := exists_triple_of_pairCovered G hcover hcd
  exact hfree ⟨f5HomOfEdges G a b c d e habc habd hcde⟩

theorem existsUnique_triple_of_pairCovered_homFree_f5 (G : KGraph 3 V)
    (hfree : G.HomFree f5) (hcover : PairCoveredOn G.toPalette Finset.univ)
    {y z : V} (hyz : y ≠ z) : ∃! x : V, {x, y, z} ∈ G.edges := by
  obtain ⟨x, hx⟩ := exists_triple_of_pairCovered G hcover hyz
  refine ⟨x, (triple_mem_rotate G x y z).mpr hx, ?_⟩
  intro a ha
  exact pair_completion_unique_of_homFree_f5 G hfree hcover
    ((triple_mem_rotate G a y z).mp ha) hx

/-- Exact sum of conditional degrees on the pair-covered support. -/
theorem sum_conditionalDegree_of_pairCovered_homFree_f5 (G : KGraph 3 V)
    (hfree : G.HomFree f5) (hcover : PairCoveredOn G.toPalette Finset.univ)
    (w : V → ℝ) (hw : IsProbabilityWeight w) :
    (∑ x : V, conditionalDegree G.toPalette w 0 x) = 1 - ∑ x : V, w x ^ 2 := by
  have hpair (y z : V) :
      (∑ x : V, if {x, y, z} ∈ G.edges then w y * w z else 0) =
        if y ≠ z then w y * w z else 0 := by
    by_cases hyz : y = z
    · subst z
      have hn (x : V) : {x, y, y} ∉ G.edges := by
        intro h
        exact (Finset.card_triple_eq_three_iff.mp (G.uniform _ h)).2.2 rfl
      simp only [hn, ite_false, ne_self_iff_false, Finset.sum_const_zero]
    · obtain ⟨a, ha, hu⟩ := existsUnique_triple_of_pairCovered_homFree_f5 G hfree hcover hyz
      rw [Finset.sum_eq_single a]
      · simp [ha, hyz]
      · intro b _ hba
        have hn : {b, y, z} ∉ G.edges := fun h => hba (hu b h)
        simp only [hn, ite_false]
      · simp
  have hterm (y z : V) : (if y ≠ z then w y * w z else 0) =
      w y * w z - (if y = z then w y ^ 2 else 0) := by
    by_cases h : y = z
    · subst z; simp; ring
    · simp [h]
  calc
    _ = ∑ x : V, ∑ y : V, ∑ z : V,
        if {x, y, z} ∈ G.edges then w y * w z else 0 := by
      simp only [conditionalDegree_toPalette_three]
    _ = ∑ y : V, ∑ z : V, ∑ x : V,
        if {x, y, z} ∈ G.edges then w y * w z else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      exact Finset.sum_comm
    _ = ∑ y : V, ∑ z : V, if y ≠ z then w y * w z else 0 := by simp only [hpair]
    _ = 1 - ∑ x : V, w x ^ 2 := by
      simp_rw [hterm, Finset.sum_sub_distrib]
      simp [← Finset.mul_sum, hw.2]

/-- Inducing the actual graph and inducing its ordered palette agree. -/
theorem toPalette_induce (G : KGraph 3 V) (s : Finset V) :
    (G.induce s).toPalette = G.toPalette.induce s := by
  have ht : (G.induce s).toPalette.tuples = (G.toPalette.induce s).tuples := by
    ext t
    rw [mem_toPalette, mem_edges_induce, mem_induce, mem_toPalette, tupleEdge_comp]
  exact congrArg Palette.mk ht

end SingletonTransfer.KGraph
