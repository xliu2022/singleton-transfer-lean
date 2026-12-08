module

public import SingletonTransfer.Structure.GraphTriangleCoreBounds
public import SingletonTransfer.Structure.GraphTriangleCorePruningCount

/-!
# Triangle cores inside a retained vertex set, expressed on the original graph

Only the reference triangle is required to lie in the retained set. Other
distinguished vertices, for example the anchors used to color link edges,
remain vertices of the original ambient graph and need not be retained.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure

open SimpleGraph

universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj]

def restrictedTriangleCoreAt (R : Finset V) (a b : V) : Finset V :=
  R.filter (fun x => G.Adj a x ∧ G.Adj b x)

omit [Fintype V] [DecidableEq V] in
@[simp] theorem mem_restrictedTriangleCoreAt (R : Finset V) (a b x : V) :
    x ∈ restrictedTriangleCoreAt G R a b ↔ x ∈ R ∧ G.Adj a x ∧ G.Adj b x := by
  simp only [restrictedTriangleCoreAt, Finset.mem_filter]

omit [Fintype V] [DecidableEq V] in
theorem restrictedTriangleCoreAt_subset (R : Finset V) (a b : V) :
    restrictedTriangleCoreAt G R a b ⊆ R := Finset.filter_subset _ _

theorem restrictedTriangleCoreAt_subset_core (R : Finset V) (a b : V) :
    restrictedTriangleCoreAt G R a b ⊆ triangleCoreAt G a b := by
  intro x hx
  exact (mem_triangleCoreAt G a b x).mpr ((mem_restrictedTriangleCoreAt G R a b x).mp hx).2

omit [Fintype V] [DecidableEq V] in
theorem restrictedTriangleCoreAt_comm (R : Finset V) (a b : V) :
    restrictedTriangleCoreAt G R a b = restrictedTriangleCoreAt G R b a := by
  ext x
  simp only [mem_restrictedTriangleCoreAt, and_comm]

omit [Fintype V] in
/-- Exact agreement with the core of the actual induced graph. -/
theorem map_triangleCoreAt_induce (R : Finset V) (a b : (R : Set V)) :
    (triangleCoreAt (G.induce (R : Set V)) a b).map
        (Function.Embedding.subtype (· ∈ (R : Set V))) =
      restrictedTriangleCoreAt G R a.val b.val := by
  ext x
  simp only [Finset.mem_map, mem_triangleCoreAt, induce_adj, mem_restrictedTriangleCoreAt,
    Function.Embedding.coe_subtype]
  constructor
  · rintro ⟨y, ⟨hay, hby⟩, rfl⟩
    exact ⟨y.property, hay, hby⟩
  · rintro ⟨hx, hax, hbx⟩
    exact ⟨⟨x, hx⟩, ⟨hax, hbx⟩, rfl⟩

omit [Fintype V] in
theorem restrictedTriangleCoreAt_card (R : Finset V) (a b : (R : Set V)) :
    (restrictedTriangleCoreAt G R a.val b.val).card =
      (triangleCoreAt (G.induce (R : Set V)) a b).card := by
  have h := congrArg Finset.card (map_triangleCoreAt_induce G R a b)
  simpa only [Finset.card_map] using h.symm

omit [Fintype V] in
theorem restrictedTriangleCore_union_card (R : Finset V) (a b c : (R : Set V)) :
    (restrictedTriangleCoreAt G R b.val c.val ∪ restrictedTriangleCoreAt G R a.val c.val ∪
      restrictedTriangleCoreAt G R a.val b.val).card =
    (triangleCoreAt (G.induce (R : Set V)) b c ∪ triangleCoreAt (G.induce (R : Set V)) a c ∪
      triangleCoreAt (G.induce (R : Set V)) a b).card := by
  have hm : (triangleCoreAt (G.induce (R : Set V)) b c ∪
        triangleCoreAt (G.induce (R : Set V)) a c ∪ triangleCoreAt (G.induce (R : Set V)) a b).map
        (Function.Embedding.subtype (· ∈ (R : Set V))) =
      restrictedTriangleCoreAt G R b.val c.val ∪ restrictedTriangleCoreAt G R a.val c.val ∪
        restrictedTriangleCoreAt G R a.val b.val := by
    rw [Finset.map_union, Finset.map_union, map_triangleCoreAt_induce,
      map_triangleCoreAt_induce, map_triangleCoreAt_induce]
  simpa only [Finset.card_map] using (congrArg Finset.card hm).symm

theorem restrictedTriangleCoreAt_independent (h4 : G.CliqueFree 4) (R : Finset V)
    {a b : V} (hab : G.Adj a b) : G.IsIndepSet (restrictedTriangleCoreAt G R a b) := by
  rw [isIndepSet_iff]
  intro x hx y hy _hxy
  exact k4Free_triangleCoreAt_not_adj G h4 hab
    (restrictedTriangleCoreAt_subset_core G R a b hx)
    (restrictedTriangleCoreAt_subset_core G R a b hy)

theorem restrictedTriangleCoreAt_pairwise (h4 : G.CliqueFree 4) (R : Finset V)
    {a b c : V} (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) :
    Disjoint (restrictedTriangleCoreAt G R b c) (restrictedTriangleCoreAt G R a c) ∧
    Disjoint (restrictedTriangleCoreAt G R b c) (restrictedTriangleCoreAt G R a b) ∧
    Disjoint (restrictedTriangleCoreAt G R a c) (restrictedTriangleCoreAt G R a b) := by
  obtain ⟨h₁, h₂, h₃⟩ := k4Free_triangleCoreAt_pairwise G h4 hab hac hbc
  exact ⟨h₁.mono (restrictedTriangleCoreAt_subset_core G R b c)
      (restrictedTriangleCoreAt_subset_core G R a c),
    h₂.mono (restrictedTriangleCoreAt_subset_core G R b c)
      (restrictedTriangleCoreAt_subset_core G R a b),
    h₃.mono (restrictedTriangleCoreAt_subset_core G R a c)
      (restrictedTriangleCoreAt_subset_core G R a b)⟩

omit [Fintype V] in
theorem restrictedTriangleCore_coverage (h4 : G.CliqueFree 4) (R : Finset V)
    (a b c : (R : Set V)) (hab : G.Adj a.val b.val) (hac : G.Adj a.val c.val)
    (hbc : G.Adj b.val c.val) {ε : ℝ}
    (hdeg : ∀ v : (R : Set V), ((2 : ℝ) / 3 - ε) * R.card ≤
      (G.induce (R : Set V)).degree v) :
    (1 - 3 * ε) * R.card ≤
      ((restrictedTriangleCoreAt G R b.val c.val ∪ restrictedTriangleCoreAt G R a.val c.val ∪
        restrictedTriangleCoreAt G R a.val b.val).card : ℝ) := by
  have hc : Fintype.card (R : Set V) = R.card := Fintype.card_of_subtype R (fun _ => Iff.rfl)
  have hdeg' : ∀ v : (R : Set V), ((2 : ℝ) / 3 - ε) * Fintype.card (R : Set V) ≤
      (G.induce (R : Set V)).degree v := by simpa only [hc] using hdeg
  have h := triangleCore_coverage (G.induce (R : Set V)) (k4Free_induce_finset G h4 R)
    hab hac hbc hdeg'
  rw [hc, ← restrictedTriangleCore_union_card G R a b c] at h
  exact h

omit [Fintype V] in
theorem restrictedTriangleCoreAt_card_lower (R : Finset V) (a b : (R : Set V)) {ε : ℝ}
    (hdeg : ∀ v : (R : Set V), ((2 : ℝ) / 3 - ε) * R.card ≤
      (G.induce (R : Set V)).degree v) :
    (1 / 3 - 2 * ε) * R.card ≤ (restrictedTriangleCoreAt G R a.val b.val).card := by
  have hc : Fintype.card (R : Set V) = R.card := Fintype.card_of_subtype R (fun _ => Iff.rfl)
  have hdeg' : ∀ v : (R : Set V), ((2 : ℝ) / 3 - ε) * Fintype.card (R : Set V) ≤
      (G.induce (R : Set V)).degree v := by simpa only [hc] using hdeg
  have h := triangleCoreAt_card_lower (G.induce (R : Set V)) a b hdeg'
  rw [hc, ← restrictedTriangleCoreAt_card G R a b] at h
  exact h

omit [Fintype V] in
theorem restrictedTriangleCoreAt_card_upper (h4 : G.CliqueFree 4) (R : Finset V)
    (a b c : (R : Set V)) (hab : G.Adj a.val b.val) (hac : G.Adj a.val c.val)
    (hbc : G.Adj b.val c.val) {ε : ℝ}
    (hdeg : ∀ v : (R : Set V), ((2 : ℝ) / 3 - ε) * R.card ≤
      (G.induce (R : Set V)).degree v) :
    ((restrictedTriangleCoreAt G R b.val c.val).card : ℝ) ≤ (1 / 3 + ε) * R.card := by
  have hc : Fintype.card (R : Set V) = R.card := Fintype.card_of_subtype R (fun _ => Iff.rfl)
  have hdeg' : ∀ v : (R : Set V), ((2 : ℝ) / 3 - ε) * Fintype.card (R : Set V) ≤
      (G.induce (R : Set V)).degree v := by simpa only [hc] using hdeg
  have h := triangleCoreAt_card_upper (G.induce (R : Set V)) (k4Free_induce_finset G h4 R)
    hab hac hbc hdeg'
  rw [hc, ← restrictedTriangleCoreAt_card G R b c] at h
  exact h

theorem map_sdiff_neighborFinset_induce (R : Finset V) (T : Finset (R : Set V))
    (v : (R : Set V)) :
    (T \ (G.induce (R : Set V)).neighborFinset v).map
        (Function.Embedding.subtype (· ∈ (R : Set V))) =
      T.map (Function.Embedding.subtype (· ∈ (R : Set V))) \ G.neighborFinset v.val := by
  ext x
  simp only [Finset.mem_map, Finset.mem_sdiff, mem_neighborFinset, induce_adj,
    Function.Embedding.coe_subtype]
  constructor
  · rintro ⟨y, ⟨hy, hny⟩, rfl⟩
    exact ⟨⟨y, hy, rfl⟩, hny⟩
  · rintro ⟨⟨y, hy, rfl⟩, hny⟩
    exact ⟨y, ⟨hy, hny⟩, rfl⟩

/-- The non-neighbour error is measured inside the retained core, while
adjacency and vertices remain those of the original ambient graph. -/
theorem restrictedTriangleCore_cross_nonNeighbors (h4 : G.CliqueFree 4) (R : Finset V)
    (a b c : (R : Set V)) (hab : G.Adj a.val b.val) (hac : G.Adj a.val c.val)
    (hbc : G.Adj b.val c.val) {x : V}
    (hx : x ∈ restrictedTriangleCoreAt G R b.val c.val) {ε : ℝ}
    (hdeg : ∀ v : (R : Set V), ((2 : ℝ) / 3 - ε) * R.card ≤
      (G.induce (R : Set V)).degree v) :
    ((restrictedTriangleCoreAt G R a.val c.val \ G.neighborFinset x).card : ℝ) ≤
      3 * ε * R.card := by
  rw [mem_restrictedTriangleCoreAt] at hx
  let v : (R : Set V) := ⟨x, hx.1⟩
  have hv : v ∈ triangleCoreAt (G.induce (R : Set V)) b c :=
    (mem_triangleCoreAt _ b c v).mpr hx.2
  have h4R := k4Free_induce_finset G h4 R
  have hd := (k4Free_triangleCoreAt_pairwise (G.induce (R : Set V)) h4R hab hac hbc).1.symm
  have hc : Fintype.card (R : Set V) = R.card := Fintype.card_of_subtype R (fun _ => Iff.rfl)
  have hdeg' : ∀ y : (R : Set V), ((2 : ℝ) / 3 - ε) * Fintype.card (R : Set V) ≤
      (G.induce (R : Set V)).degree y := by simpa only [hc] using hdeg
  have h := triangleCoreAt_few_nonNeighbors_in_disjoint_set (G.induce (R : Set V)) h4R
    hbc hv hd hdeg'
  rw [hc] at h
  have hm := map_sdiff_neighborFinset_induce G R (triangleCoreAt (G.induce (R : Set V)) a c) v
  rw [map_triangleCoreAt_induce] at hm
  have he := congrArg Finset.card hm
  simp only [Finset.card_map] at he
  rw [← he]
  exact h

end SingletonTransfer.Structure
