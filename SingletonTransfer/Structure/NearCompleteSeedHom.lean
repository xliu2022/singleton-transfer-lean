module

public import SingletonTransfer.Structure.NearCompleteSeedMissing
public import SingletonTransfer.Structure.NearCompleteTripleAlgebra
public import SingletonTransfer.Palette.OptimalSupport

/-!
# Pair-covered complements and actual non-homomorphic finite seeds

The complements of the constructed regular missing graphs have the same
order and edge count.  Pair coverage makes every homomorphism injective;
equal finite edge counts turn it into an isomorphism.  Complementing then
preserves the missing-graph pair invariant and determines the original index.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Structure.NearComplete

open KGraph Palette
open scoped BigOperators
attribute [local instance] Classical.propDecidable

universe u v
variable {V : Type u} {W : Type v}
  [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

theorem completeTriple_relabel (σ : V ≃ W) :
    (completeTriple V).relabel σ = completeTriple W := by
  apply KGraph.ext
  ext e
  constructor
  · intro he
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp he
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
      rw [Finset.card_image_of_injective _ σ.injective]
      exact (Finset.mem_powersetCard.mp hs).2⟩
  · intro he
    refine Finset.mem_image.mpr ⟨e.image σ.symm, ?_, ?_⟩
    · exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
        rw [Finset.card_image_of_injective _ σ.symm.injective]
        exact (Finset.mem_powersetCard.mp he).2⟩
    · simp only [Finset.image_image, Equiv.self_comp_symm, Finset.image_id]

theorem tripleComplement_relabel (S : KGraph 3 V) (σ : V ≃ W) :
    (tripleComplement S).relabel σ = tripleComplement (S.relabel σ) := by
  apply KGraph.ext
  change (((completeTriple V).edges \ S.edges).image (Finset.image σ)) = _
  rw [Finset.image_sdiff _ _ (Finset.image_injective σ.injective)]
  change ((completeTriple V).relabel σ).edges \ (S.relabel σ).edges = _
  rw [completeTriple_relabel]
  rfl

omit [Fintype W] [DecidableEq W] in
theorem tripleComplement_involutive (S : KGraph 3 V) :
    tripleComplement (tripleComplement S) = S := by
  apply KGraph.ext
  ext e
  have he := fun h : e ∈ S.edges => edges_subset_completeTriple S h
  simp only [tripleComplement, Finset.mem_sdiff]
  tauto

omit [Fintype W] [DecidableEq W] in
theorem edges_card_tripleComplement (S : KGraph 3 V) :
    (tripleComplement S).edges.card = (Fintype.card V).choose 3 - S.edges.card := by
  rw [tripleComplement, Finset.card_sdiff_of_subset (edges_subset_completeTriple S)]
  simp only [completeTriple, Finset.card_powersetCard, Finset.card_univ]

omit [Fintype W] [DecidableEq W] in
theorem pairCodegree_completeTriple {x y : V} (hxy : x ≠ y) :
    (completeTriple V).pairCodegree x y = Fintype.card V - 2 := by
  let P := (Finset.univ : Finset V) \ {x, y}
  have heq : (completeTriple V).pairEdges x y = P.image (fun z => insert z {x, y}) := by
    ext e
    constructor
    · intro he
      obtain ⟨he, hx, hy, _⟩ := (mem_pairEdges _ _ _ _).mp he
      have hcard := (completeTriple V).uniform _ he
      have hpair : ({x, y} : Finset V) ⊆ e := by
        simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
        exact ⟨hx, hy⟩
      have hdiff : (e \ {x, y}).card = 1 := by
        rw [Finset.card_sdiff_of_subset hpair, hcard, Finset.card_pair hxy]
      obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hdiff
      have hzmem : z ∈ e \ {x, y} := by rw [hz]; simp
      have hp : z ∈ P := Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hzmem).2⟩
      refine Finset.mem_image.mpr ⟨z, hp, ?_⟩
      calc
        insert z {x, y} = (e \ {x, y}) ∪ {x, y} := by rw [hz]; ext v; simp; tauto
        _ = e := Finset.sdiff_union_of_subset hpair
    · intro he
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp he
      have hznot := (Finset.mem_sdiff.mp hz).2
      exact (mem_pairEdges _ _ _ _).mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
          rw [Finset.card_insert_of_notMem hznot, Finset.card_pair hxy]⟩,
          by simp, by simp, hxy⟩
  have hinj : Set.InjOn (fun z : V => insert z ({x, y} : Finset V)) P := by
    intro a ha b _ hab
    exact (Finset.insert_inj (Finset.mem_sdiff.mp ha).2).mp hab
  rw [pairCodegree, heq, Finset.card_image_of_injOn hinj]
  simp only [P, Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_univ, Finset.card_pair hxy]

omit [Fintype W] [DecidableEq W] in
theorem pairCodegree_tripleComplement (S : KGraph 3 V) (x y : V) :
    (tripleComplement S).pairCodegree x y =
      (completeTriple V).pairCodegree x y - S.pairCodegree x y := by
  have hsub : S.pairEdges x y ⊆ (completeTriple V).pairEdges x y := by
    intro e he
    obtain ⟨he, hx, hy, hxy⟩ := (mem_pairEdges _ _ _ _).mp he
    exact (mem_pairEdges _ _ _ _).mpr ⟨edges_subset_completeTriple S he, hx, hy, hxy⟩
  have he : (tripleComplement S).pairEdges x y =
      (completeTriple V).pairEdges x y \ S.pairEdges x y := by
    ext e
    simp only [mem_pairEdges, Finset.mem_sdiff, tripleComplement]
    tauto
  simp only [pairCodegree, he, Finset.card_sdiff_of_subset hsub]

omit [Fintype V] [Fintype W] [DecidableEq W] in
theorem pairCodegree_le_vertexDegree (S : KGraph 3 V) (x y : V) :
    S.pairCodegree x y ≤ S.vertexDegree x := by
  apply Finset.card_le_card
  intro e he
  obtain ⟨he, hx, _, _⟩ := (mem_pairEdges _ _ _ _).mp he
  exact (mem_vertexEdges _ _ _).mpr ⟨he, hx⟩

omit [Fintype W] [DecidableEq W] in
theorem pairCoveredOn_tripleComplement (S : KGraph 3 V)
    (hS : ∀ x, S.vertexDegree x = 3) (hn : 6 ≤ Fintype.card V) :
    PairCoveredOn (tripleComplement S).toPalette Finset.univ := by
  intro x _ y _ hxy
  have hd := pairCodegree_le_vertexDegree S x y
  rw [hS x] at hd
  have hpos : 0 < (tripleComplement S).pairCodegree x y := by
    rw [pairCodegree_tripleComplement, pairCodegree_completeTriple hxy]
    omega
  obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
  obtain ⟨he, hx, hy, _⟩ := (mem_pairEdges _ _ _ _).mp he
  obtain ⟨t, ht, hte⟩ := ((tripleComplement S).mem_edges_iff e).mp he
  refine ⟨t, ht, fun _ => Finset.mem_univ _, ?_, ?_⟩
  · exact mem_tupleEdge.mp (hte.symm ▸ hx)
  · exact mem_tupleEdge.mp (hte.symm ▸ hy)

end SingletonTransfer.Structure.NearComplete

namespace SingletonTransfer.KGraph

open Palette

universe u v
variable {V : Type u} {W : Type v} [Fintype V] [DecidableEq V] [DecidableEq W]

theorem Hom.injective_of_pairCovered {G : KGraph 3 V} {H : KGraph 3 W}
    (f : Hom G H) (hG : PairCoveredOn G.toPalette Finset.univ) : Function.Injective f := by
  intro x y hxy
  by_contra hne
  obtain ⟨t, ht, _, hx, hy⟩ := hG x (Finset.mem_univ _) y (Finset.mem_univ _) hne
  exact hne (f.injective_on_edge (mem_toPalette.mp ht)
    (mem_tupleEdge.mpr hx) (mem_tupleEdge.mpr hy) hxy)

omit [Fintype V] [DecidableEq V] [DecidableEq W] in
theorem exists_relabel_eq_of_hom_of_pairCovered {n : ℕ} (G H : KGraph 3 (Fin n))
    (hG : PairCoveredOn G.toPalette Finset.univ)
    (hc : G.edges.card = H.edges.card) (f : Hom G H) :
    ∃ e : Equiv.Perm (Fin n), G.relabel e = H := by
  have hinj := f.injective_of_pairCovered hG
  let e := Equiv.ofBijective f ⟨hinj, Finite.surjective_of_injective hinj⟩
  refine ⟨e, KGraph.ext ?_⟩
  apply Finset.eq_of_subset_of_card_le
  · intro s hs
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hs
    exact f.map_edge a ha
  · rw [card_edges_relabel, hc]

end SingletonTransfer.KGraph

namespace SingletonTransfer.Structure.NearCompleteSeeds

open KGraph Palette NearComplete

def graph (L i : ℕ) (hi : i ≤ L) : KGraph 3 (Fin (28 * L)) :=
  tripleComplement (missing L i hi)

theorem graph_edges_card (L i : ℕ) (hi : i ≤ L) :
    (graph L i hi).edges.card = (28 * L).choose 3 - 28 * L := by
  rw [graph, edges_card_tripleComplement, missing_edges_card]
  simp only [Fintype.card_fin]

theorem graph_pairCovered (L i : ℕ) (hi : i ≤ L) (hL : 0 < L) :
    PairCoveredOn (graph L i hi).toPalette Finset.univ :=
  pairCoveredOn_tripleComplement (missing L i hi) (missing_vertexDegree L i hi)
    (by simp only [Fintype.card_fin]; omega)

theorem graph_edges_nonempty (L i : ℕ) (hi : i ≤ L) (hL : 0 < L) :
    (graph L i hi).edges.Nonempty := by
  let x : Fin (28 * L) := ⟨0, by omega⟩
  let y : Fin (28 * L) := ⟨1, by omega⟩
  have hxy : x ≠ y := by
    intro h
    have he := congrArg Fin.val h
    simp only [x, y] at he
    omega
  obtain ⟨t, ht, _⟩ := graph_pairCovered L i hi hL x
    (Finset.mem_univ _) y (Finset.mem_univ _) hxy
  exact ⟨tupleEdge t, mem_toPalette.mp ht⟩

theorem eq_of_hom (L i j : ℕ) (hi : i ≤ L) (hj : j ≤ L) (hL : 0 < L)
    (f : KGraph.Hom (graph L i hi) (graph L j hj)) : i = j := by
  obtain ⟨e, he⟩ := exists_relabel_eq_of_hom_of_pairCovered
    (graph L i hi) (graph L j hj) (graph_pairCovered L i hi hL)
    (by rw [graph_edges_card, graph_edges_card]) f
  have hmissing := congrArg tripleComplement he
  rw [graph, graph, tripleComplement_relabel, tripleComplement_involutive,
    tripleComplement_involutive] at hmissing
  exact eq_of_missing_relabel L i j hi hj e hmissing

theorem not_nonempty_hom (L i j : ℕ) (hi : i ≤ L) (hj : j ≤ L)
    (hL : 0 < L) (hij : i ≠ j) :
    ¬ Nonempty (KGraph.Hom (graph L i hi) (graph L j hj)) := by
  rintro ⟨f⟩
  exact hij (eq_of_hom L i j hi hj hL f)

end SingletonTransfer.Structure.NearCompleteSeeds
