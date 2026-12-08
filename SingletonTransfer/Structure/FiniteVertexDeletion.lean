module

public import SingletonTransfer.Structure.EditPairDegree
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Powerset

/-!
# Vertex degrees and actual deletion of finite vertex sets

The degree is the number of original unordered edges incident with a vertex.
The pair-degree row identity retains the factor `k - 1`. Deletion estimates
refer to actual induced edges and to the original vertex set.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.KGraph

open scoped BigOperators
attribute [local instance] Classical.propDecidable

universe u
variable {k : ℕ} {V : Type u} [DecidableEq V]

def vertexEdges (G : KGraph k V) (x : V) : Finset (Finset V) :=
  G.edges.filter (x ∈ ·)

def vertexDegree (G : KGraph k V) (x : V) : ℕ := (G.vertexEdges x).card

@[simp] theorem mem_vertexEdges (G : KGraph k V) (x : V) (e : Finset V) :
    e ∈ G.vertexEdges x ↔ e ∈ G.edges ∧ x ∈ e := by
  simp [vertexEdges]

variable [Fintype V]

/-- An incident edge contributes once for every vertex other than the
fixed vertex. The diagonal pair degree remains zero. -/
theorem sum_pairCodegree_vertex (G : KGraph k V) (x : V) :
    ∑ y : V, G.pairCodegree x y = (k - 1) * G.vertexDegree x := by
  calc
    _ = ∑ y : V, ∑ e ∈ G.edges, if x ∈ e ∧ y ∈ e ∧ x ≠ y then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro y _
      simp only [pairCodegree, pairEdges, Finset.card_eq_sum_ones, Finset.sum_filter,
        Finset.mem_offDiag]
    _ = ∑ e ∈ G.edges, ∑ y : V, if x ∈ e ∧ y ∈ e ∧ x ≠ y then 1 else 0 :=
      Finset.sum_comm
    _ = ∑ e ∈ G.edges, if x ∈ e then k - 1 else 0 := by
      apply Finset.sum_congr rfl
      intro e he
      by_cases hx : x ∈ e
      · have hf : (Finset.univ.filter (fun y : V => y ∈ e ∧ x ≠ y)) = e.erase x := by
          ext y
          simp [and_comm, ne_comm]
        simp only [hx, true_and, ite_true]
        rw [← Finset.sum_filter, hf]
        simp [Finset.card_erase_of_mem hx, G.uniform e he]
      · simp [hx]
    _ = (k - 1) * G.vertexDegree x := by
      rw [← Finset.sum_filter]
      simp [vertexDegree, vertexEdges, Nat.mul_comm]

/-- A pair is completed by at most all `(k-2)`-subsets of the ambient set. -/
theorem pairCodegree_le_choose (G : KGraph k V) (x y : V) :
    G.pairCodegree x y ≤ (Fintype.card V).choose (k - 2) := by
  by_cases hxy : x = y
  · subst y
    simp
  have hsub {e : Finset V} (he : e ∈ G.pairEdges x y) : ({x, y} : Finset V) ⊆ e := by
    obtain ⟨_, hx, hy, _⟩ := (mem_pairEdges G x y e).mp he
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hx
    · simpa only [Finset.mem_singleton.mp hz] using hy
  have hinj : Set.InjOn (fun e : Finset V => e \ {x, y}) (G.pairEdges x y) := by
    intro e he f hf hef
    calc
      e = (e \ {x, y}) ∪ {x, y} := (Finset.sdiff_union_of_subset (hsub he)).symm
      _ = (f \ {x, y}) ∪ {x, y} := congrArg (· ∪ {x, y}) hef
      _ = f := Finset.sdiff_union_of_subset (hsub hf)
  have hc : (G.pairEdges x y).image (fun e => e \ {x, y}) ⊆
      (Finset.univ : Finset V).powersetCard (k - 2) := by
    intro t ht
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp ht
    apply Finset.mem_powersetCard.mpr
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_sdiff_of_subset (hsub he),
      G.uniform e ((mem_pairEdges G x y e).mp he).1, Finset.card_pair hxy]
  have hcard := Finset.card_le_card hc
  simpa only [Finset.card_image_of_injOn hinj, Finset.card_powersetCard,
    Finset.card_univ, pairCodegree] using hcard

/-- The normalized row is the actual ordinary vertex degree for triples. -/
theorem mean_normalizedPairDegree_triple (G : KGraph 3 V) (x : V) :
    (∑ y : V, G.normalizedPairDegree x y) / (Fintype.card V : ℝ) =
      2 * (G.vertexDegree x : ℝ) / (Fintype.card V : ℝ)^2 := by
  simp only [normalizedPairDegree, Nat.reduceSub, Nat.factorial_one, Nat.cast_one, pow_one]
  rw [← Finset.mul_sum]
  have hs : (∑ y : V, (G.pairCodegree x y : ℝ)) = 2 * (G.vertexDegree x : ℝ) := by
    exact_mod_cast G.sum_pairCodegree_vertex x
  rw [hs]
  ring

theorem vertexDegree_triple_le_square (G : KGraph 3 V) (x : V) :
    G.vertexDegree x ≤ (Fintype.card V)^2 := by
  have hs := G.sum_pairCodegree_vertex x
  have hb : (∑ y : V, G.pairCodegree x y) ≤ (Fintype.card V)^2 := by
    calc
      _ ≤ ∑ _y : V, Fintype.card V := Finset.sum_le_sum fun y _ => by
        simpa using G.pairCodegree_le_choose x y
      _ = _ := by simp [pow_two]
  norm_num at hs
  omega

/-- Every edge lost on restricting to `S` meets its actual complement. -/
theorem card_edges_sub_induce_le_sum_vertexDegree (G : KGraph k V) (S : Finset V) :
    G.edges.card - (G.induce S).edges.card ≤ ∑ x ∈ Sᶜ, G.vertexDegree x := by
  have he : G.edges \ G.edges.filter (· ⊆ S) ⊆ Sᶜ.biUnion G.vertexEdges := by
    intro e he
    obtain ⟨heG, heS⟩ := Finset.mem_sdiff.mp he
    have hnot : ¬e ⊆ S := by simpa [heG] using heS
    obtain ⟨x, hxe, hxS⟩ := Finset.not_subset.mp hnot
    exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_compl.mpr hxS,
      (mem_vertexEdges G x e).mpr ⟨heG, hxe⟩⟩
  calc
    _ = (G.edges \ G.edges.filter (· ⊆ S)).card := by
      rw [card_edges_induce, Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
    _ ≤ (Sᶜ.biUnion G.vertexEdges).card := Finset.card_le_card he
    _ ≤ _ := Finset.card_biUnion_le

theorem card_edges_sub_induce_triple_le (G : KGraph 3 V) (S : Finset V) :
    G.edges.card - (G.induce S).edges.card ≤ Sᶜ.card * (Fintype.card V)^2 := by
  refine (G.card_edges_sub_induce_le_sum_vertexDegree S).trans ?_
  calc
    _ ≤ ∑ _x ∈ Sᶜ, (Fintype.card V)^2 :=
      Finset.sum_le_sum fun x _ => G.vertexDegree_triple_le_square x
    _ = _ := by simp

omit [Fintype V] in
/-- The degree in an induced graph counts precisely the old incident edges
whose remaining vertices are also retained. -/
theorem vertexDegree_induce (G : KGraph k V) (S : Finset V) (x : S) :
    (G.induce S).vertexDegree x = ((G.vertexEdges x.val).filter (· ⊆ S)).card := by
  unfold vertexDegree
  apply Finset.card_bij (fun e _ => e.image Subtype.val)
  · intro e he
    obtain ⟨heG, hxe⟩ := (mem_vertexEdges (G.induce S) x e).mp he
    refine Finset.mem_filter.mpr ⟨(mem_vertexEdges G x.val _).mpr
      ⟨(mem_edges_induce G S e).mp heG,
        Finset.mem_image.mpr ⟨x, hxe, rfl⟩⟩, ?_⟩
    intro y hy
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hy
    exact z.property
  · intro e _ f _ hef
    exact Finset.image_injective Subtype.val_injective hef
  · intro e he
    obtain ⟨heV, heS⟩ := Finset.mem_filter.mp he
    obtain ⟨heG, hxe⟩ := (mem_vertexEdges G x.val e).mp heV
    let t : Finset S := e.subtype (· ∈ S)
    have himage : t.image Subtype.val = e := by
      ext y
      constructor
      · intro hy
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
        exact Finset.mem_subtype.mp hz
      · intro hy
        exact Finset.mem_image.mpr ⟨⟨y, heS hy⟩, Finset.mem_subtype.mpr hy, rfl⟩
    refine ⟨t, (mem_vertexEdges (G.induce S) x t).mpr ⟨?_, ?_⟩, himage⟩
    · rw [mem_edges_induce, himage]
      exact heG
    · exact Finset.mem_subtype.mpr hxe

/-- Deleting vertices removes from the link of a retained vertex only
edges containing at least one of the deleted vertices. -/
theorem vertexDegree_le_induce_add_pairCodegrees (G : KGraph k V)
    (S : Finset V) (x : S) :
    G.vertexDegree x.val ≤ (G.induce S).vertexDegree x +
      ∑ y ∈ Sᶜ, G.pairCodegree x.val y := by
  have hs : ((G.vertexEdges x.val).filter (· ⊆ S)).card ≤ G.vertexDegree x.val :=
    Finset.card_le_card (Finset.filter_subset _ _)
  have he : G.vertexEdges x.val \ (G.vertexEdges x.val).filter (· ⊆ S) ⊆
      Sᶜ.biUnion (G.pairEdges x.val) := by
    intro e he
    obtain ⟨heV, heS⟩ := Finset.mem_sdiff.mp he
    obtain ⟨heG, hxe⟩ := (mem_vertexEdges G x.val e).mp heV
    have hnot : ¬e ⊆ S := by simpa [heV] using heS
    obtain ⟨y, hye, hyS⟩ := Finset.not_subset.mp hnot
    refine Finset.mem_biUnion.mpr ⟨y, Finset.mem_compl.mpr hyS,
      (mem_pairEdges G x.val y e).mpr ⟨heG, hxe, hye, ?_⟩⟩
    intro hxy
    exact hyS (hxy ▸ x.property)
  have hc : G.vertexDegree x.val - (G.induce S).vertexDegree x ≤
      ∑ y ∈ Sᶜ, G.pairCodegree x.val y := by
    calc
      _ = (G.vertexEdges x.val \ (G.vertexEdges x.val).filter (· ⊆ S)).card := by
        rw [vertexDegree_induce,
          Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
        rfl
      _ ≤ (Sᶜ.biUnion (G.pairEdges x.val)).card := Finset.card_le_card he
      _ ≤ _ := Finset.card_biUnion_le
  rw [← vertexDegree_induce] at hs
  omega

/-- At most `|V \ S| * |V|` edges in a retained triple-system link are lost. -/
theorem vertexDegree_triple_le_induce_add (G : KGraph 3 V)
    (S : Finset V) (x : S) :
    G.vertexDegree x.val ≤ (G.induce S).vertexDegree x + Sᶜ.card * Fintype.card V := by
  refine (G.vertexDegree_le_induce_add_pairCodegrees S x).trans (Nat.add_le_add_left ?_ _)
  calc
    _ ≤ ∑ _y ∈ Sᶜ, Fintype.card V := Finset.sum_le_sum fun y _ => by
      simpa using G.pairCodegree_le_choose x.val y
    _ = _ := by simp

end SingletonTransfer.KGraph
