module

public import SingletonTransfer.Structure.CancellativeStabilityColors
public import SingletonTransfer.Structure.CancellativeStabilityBadEdges
public import SingletonTransfer.Structure.TripartiteRealization

/-!
# Actual tripartition and bad-edge cover from a cancellative color frame

Retain the entire chosen main core and only the normal type in each other
core.  The actual disjoint retained parts define a three-color label on the
original vertices.  Every excluded hyperedge either meets the explicitly
discarded vertices or contains an explicitly missing ordinary graph pair.
The final bounds count original unordered edges.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.KGraph.CancellativeColorFrame

open Structure
open scoped BigOperators
attribute [local instance] Classical.propDecidable

universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
  {H : KGraph 3 V} (F : CancellativeColorFrame H)

def retainedPart (R : Finset V) (main i : Fin 3) : Finset V :=
  if i = main then F.corePart R i else F.normalPart R i

def retainedVertices (R : Finset V) (main : Fin 3) : Finset V :=
  Finset.univ.biUnion (F.retainedPart R main)

def recoveryBadVertices (R : Finset V) (main : Fin 3) : Finset V :=
  (F.retainedVertices R main)ᶜ

def recoveryBadPairs (R : Finset V) (main : Fin 3) : Finset (V × V) :=
  (Finset.univ.erase main).biUnion fun i =>
    missingOrderedPairs F.graph (F.normalPart R main) (F.normalPart R i)

omit [Fintype V] in
theorem retainedPart_subset_corePart (R : Finset V) (main i : Fin 3) :
    F.retainedPart R main i ⊆ F.corePart R i := by
  by_cases hi : i = main
  · simp only [retainedPart, ite_eq_left hi]
    exact Finset.Subset.refl _
  · simp only [retainedPart, ite_eq_right hi]
    exact F.normalPart_subset_corePart R i

omit [Fintype V] in
theorem mem_retainedPart_iff (hH : H.Cancellative) (R : Finset V) (main i : Fin 3)
    (x : V) : x ∈ F.retainedPart R main i ↔
      x ∈ F.normalPart R i ∨ i = main ∧ x ∈ F.flippedPart R i := by
  by_cases hi : i = main
  · simp only [retainedPart, hi, ite_true,
      F.corePart_eq_normal_union_flipped hH, Finset.mem_union, true_and]
  · simp only [retainedPart, hi, ite_false, false_and, or_false]

omit [Fintype V] in
theorem retainedParts_disjoint (h4 : F.graph.CliqueFree 4) (R : Finset V)
    (main : Fin 3) {i j : Fin 3} (hij : i ≠ j) :
    Disjoint (F.retainedPart R main i) (F.retainedPart R main j) :=
  (F.coreParts_disjoint h4 R hij).mono
    (F.retainedPart_subset_corePart R main i) (F.retainedPart_subset_corePart R main j)

/-- Bad vertices are given an arbitrary color; every retained vertex gets
the unique color of its actual retained part. -/
def recoveryLabel (R : Finset V) (main : Fin 3) (x : V) : Fin 3 :=
  if hx : ∃ i : Fin 3, x ∈ F.retainedPart R main i then Classical.choose hx else 0

omit [Fintype V] in
theorem recoveryLabel_eq_of_mem (h4 : F.graph.CliqueFree 4) (R : Finset V)
    (main : Fin 3) {i : Fin 3} {x : V} (hx : x ∈ F.retainedPart R main i) :
    F.recoveryLabel R main x = i := by
  have hex : ∃ i : Fin 3, x ∈ F.retainedPart R main i := ⟨i, hx⟩
  simp only [recoveryLabel, dite_eq_left hex]
  by_contra hne
  exact Finset.disjoint_left.mp (F.retainedParts_disjoint h4 R main hne)
    (Classical.choose_spec hex) hx

theorem exists_retainedPart_of_not_bad (R : Finset V) (main : Fin 3) {x : V}
    (hx : x ∉ F.recoveryBadVertices R main) :
    ∃ i : Fin 3, x ∈ F.retainedPart R main i := by
  have hm : x ∈ F.retainedVertices R main := by
    simpa only [recoveryBadVertices, Finset.mem_compl, not_not] using hx
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hm
  exact ⟨i, hi⟩

omit [Fintype V] in
theorem pair_mem_recoveryBadPairs (R : Finset V) (main : Fin 3)
    {i : Fin 3} (hi : i ≠ main) {x y : V}
    (hx : x ∈ F.normalPart R main) (hy : y ∈ F.normalPart R i)
    (hxy : ¬ F.graph.Adj x y) : (x, y) ∈ F.recoveryBadPairs R main := by
  exact Finset.mem_biUnion.mpr ⟨i, by simp [hi],
    (mem_missingOrderedPairs F.graph _ _ _).mpr ⟨hx, hy, hxy⟩⟩

omit [Fintype V] in
/-- A same-part pair in a retained hyperedge yields an actual missing pair.
The four normal/flipped cases use only the proved pointwise color facts. -/
theorem same_retainedPart_edge_has_missing_pair (hH : H.Cancellative)
    (R : Finset V) (main : Fin 3) {i j : Fin 3} {x y z : V}
    (hx : x ∈ F.retainedPart R main i) (hy : y ∈ F.retainedPart R main i)
    (hz : z ∈ F.retainedPart R main j) (he : {x, y, z} ∈ H.edges) :
    (x, z) ∈ F.recoveryBadPairs R main ∨ (y, z) ∈ F.recoveryBadPairs R main := by
  have hxy : {y, x, z} ∈ H.edges := by simpa only [Finset.insert_comm] using he
  have hxz : {x, z, y} ∈ H.edges := by
    convert he using 1
    ext a
    simp
    tauto
  have hyz : {y, z, x} ∈ H.edges := (triple_mem_rotate H x y z).mp he
  rcases (F.mem_retainedPart_iff hH R main i x).mp hx with hxn | ⟨hi, hxf⟩ <;>
    rcases (F.mem_retainedPart_iff hH R main i y).mp hy with hyn | ⟨hi', hyf⟩
  · exact (F.normalPart_pair_not_covered hH R i hxn hyn z he).elim
  · subst i
    rcases (F.mem_retainedPart_iff hH R main j z).mp hz with hzn | ⟨hj, hzf⟩
    · by_cases hj : j = main
      · subst j
        exact (F.normalPart_pair_not_covered hH R main hxn hzn y hxz).elim
      · exact Or.inl (F.pair_mem_recoveryBadPairs R main hj hxn hzn
          (F.mixed_same_core_edge_forces_missing_pair hH R (Ne.symm hj) hyf hxn hzn hxy))
    · subst j
      exact (F.flippedPart_pair_not_covered hH R main hyf hzf x hyz).elim
  · subst i
    rcases (F.mem_retainedPart_iff hH R main j z).mp hz with hzn | ⟨hj, hzf⟩
    · by_cases hj : j = main
      · subst j
        exact (F.normalPart_pair_not_covered hH R main hyn hzn x hyz).elim
      · exact Or.inr (F.pair_mem_recoveryBadPairs R main hj hyn hzn
          (F.mixed_same_core_edge_forces_missing_pair hH R (Ne.symm hj) hxf hyn hzn he))
    · subst j
      exact (F.flippedPart_pair_not_covered hH R main hxf hzf y hxz).elim
  · exact (F.flippedPart_pair_not_covered hH R i hxf hyf z he).elim

omit [Fintype V] in
private theorem exists_third_of_card_three {e : Finset V} (he : e.card = 3)
    {x y : V} (hx : x ∈ e) (hy : y ∈ e) (hxy : x ≠ y) :
    ∃ z, e = {x, y, z} := by
  have hp : ({x, y} : Finset V) ⊆ e := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨hx, hy⟩
  have hc : (e \ {x, y}).card = 1 := by
    have hh := Finset.card_sdiff_add_card_eq_card hp
    rw [Finset.card_pair hxy, he] at hh
    omega
  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hc
  refine ⟨z, ?_⟩
  calc
    e = (e \ {x, y}) ∪ {x, y} := (Finset.sdiff_union_of_subset hp).symm
    _ = {x, y, z} := by rw [hz]; ext a; simp; tauto

/-- Every actual original edge missed by the recovered complete tripartite
graph has an explicitly identified exceptional vertex or missing pair. -/
theorem recovery_bad_edge_cover (hH : H.Cancellative) (h4 : F.graph.CliqueFree 4)
    (R : Finset V) (main : Fin 3) (e : Finset V) (he : e ∈ H.edges)
    (hbad : e ∉ (tripartiteGraph (F.recoveryLabel R main)).edges) :
    (∃ x ∈ F.recoveryBadVertices R main, x ∈ e) ∨
      ∃ p ∈ F.recoveryBadPairs R main, p.1 ∈ e ∧ p.2 ∈ e ∧ p.1 ≠ p.2 := by
  by_cases hvertex : ∃ x ∈ F.recoveryBadVertices R main, x ∈ e
  · exact Or.inl hvertex
  have hret (x : V) (hx : x ∈ e) : ∃ i, x ∈ F.retainedPart R main i :=
    F.exists_retainedPart_of_not_bad R main (fun h => hvertex ⟨x, h, hx⟩)
  have hni : ¬ Set.InjOn (F.recoveryLabel R main) (e : Set V) := by
    intro hi
    exact hbad ((mem_tripartiteGraph_iff _ _).mpr ⟨H.uniform _ he, hi⟩)
  simp only [Set.InjOn] at hni
  push Not at hni
  obtain ⟨x, hx, y, hy, hlabel, hxy⟩ := hni
  obtain ⟨z, heq⟩ := exists_third_of_card_three (H.uniform _ he) hx hy hxy
  obtain ⟨i, hxi⟩ := hret x hx
  obtain ⟨j, hyj⟩ := hret y hy
  have hij : i = j :=
    (F.recoveryLabel_eq_of_mem h4 R main hxi).symm.trans
      (hlabel.trans (F.recoveryLabel_eq_of_mem h4 R main hyj))
  subst j
  have hz : z ∈ e := by rw [heq]; simp
  obtain ⟨l, hzl⟩ := hret z hz
  have he' : {x, y, z} ∈ H.edges := heq ▸ he
  have hd := Finset.card_triple_eq_three_iff.mp (H.uniform _ he')
  rcases F.same_retainedPart_edge_has_missing_pair hH R main hxi hyj hzl he' with hm | hm
  · exact Or.inr ⟨(x, z), hm, hx, hz, hd.2.1⟩
  · exact Or.inr ⟨(y, z), hm, hy, hz, hd.2.2⟩

/-- Actual excluded-edge bound for the recovered label on the original host. -/
theorem recovery_bad_edge_count (hH : H.Cancellative) (h4 : F.graph.CliqueFree 4)
    (R : Finset V) (main : Fin 3) :
    (H.edges \ (tripartiteGraph (F.recoveryLabel R main)).edges).card ≤
      (F.recoveryBadVertices R main).card * (Fintype.card V)^2 +
        (F.recoveryBadPairs R main).card * Fintype.card V :=
  H.card_edges_sdiff_le_of_vertex_pair_cover _ _ _ (F.recovery_bad_edge_cover hH h4 R main)

/-- Only vertices outside the cores and flipped vertices in the two
non-main cores are discarded. -/
theorem recoveryBadVertices_card_le (hH : H.Cancellative) (R : Finset V) (main : Fin 3) :
    (F.recoveryBadVertices R main).card ≤
      (Finset.univ \ Finset.univ.biUnion (F.corePart R)).card +
        ∑ i ∈ Finset.univ.erase main, (F.flippedPart R i).card := by
  have hsub : F.recoveryBadVertices R main ⊆
      (Finset.univ \ Finset.univ.biUnion (F.corePart R)) ∪
        (Finset.univ.erase main).biUnion (F.flippedPart R) := by
    intro x hx
    have hn : x ∉ F.retainedVertices R main := Finset.mem_compl.mp hx
    by_cases hc : x ∈ Finset.univ.biUnion (F.corePart R)
    · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hc
      rw [F.corePart_eq_normal_union_flipped hH] at hi
      rcases Finset.mem_union.mp hi with hin | hif
      · have hk : x ∈ F.retainedPart R main i :=
          (F.mem_retainedPart_iff hH R main i x).mpr (Or.inl hin)
        exact (hn (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hk⟩)).elim
      · have hne : i ≠ main := by
          intro he
          have hk : x ∈ F.retainedPart R main i :=
            (F.mem_retainedPart_iff hH R main i x).mpr (Or.inr ⟨he, hif⟩)
          exact hn (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hk⟩)
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, by simp [hne], hif⟩)
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hc⟩)
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left Finset.card_biUnion_le _))

omit [Fintype V] in
theorem recoveryBadPairs_card_le (R : Finset V) (main : Fin 3) :
    (F.recoveryBadPairs R main).card ≤
      ∑ i ∈ Finset.univ.erase main,
        (missingOrderedPairs F.graph (F.normalPart R main) (F.normalPart R i)).card :=
  Finset.card_biUnion_le

end SingletonTransfer.KGraph.CancellativeColorFrame
