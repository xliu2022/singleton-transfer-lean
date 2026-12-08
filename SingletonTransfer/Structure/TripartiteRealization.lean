module

public import SingletonTransfer.Structure.TripartiteBalance
public import SingletonTransfer.Structure.TemplateEdit
public import SingletonTransfer.Hypergraph.CloneDensity

/-!
# Actual complete tripartite realizations on a prescribed vertex set
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure

open KGraph Palette WeightedKernel Constructions Filter
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

def tripartiteGraph (label : V → Fin 3) : KGraph 3 V := (edgeGraph 3).clone label

omit [DecidableEq V] in
theorem mem_tripartiteGraph_iff (label : V → Fin 3) (e : Finset V) :
    e ∈ (tripartiteGraph label).edges ↔ e.card = 3 ∧ Set.InjOn label e := by
  rw [tripartiteGraph, KGraph.mem_clone]
  simp only [edgeGraph, Finset.mem_singleton]
  constructor
  · rintro ⟨he, himage⟩
    refine ⟨he, Finset.card_image_iff.mp ?_⟩
    rw [himage, Finset.card_univ, Fintype.card_fin, he]
  · rintro ⟨he, hinj⟩
    refine ⟨he, Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_⟩
    rw [Finset.card_image_of_injOn hinj, Finset.card_univ, Fintype.card_fin, he]

theorem tripartiteGraph_homFree_f5 (label : V → Fin 3) :
    (tripartiteGraph label).HomFree f5 :=
  edgeGraph_three_homFree_f5.precomp ((edgeGraph 3).cloneProjection label)

theorem tripartiteGraph_cancellative (label : V → Fin 3) :
    (tripartiteGraph label).Cancellative :=
  cancellative_of_homFree_f5 (tripartiteGraph_homFree_f5 label)

theorem tripartiteGraph_edge_bound (label : V → Fin 3) :
    ((tripartiteGraph label).edges.card : ℝ) ≤ (Fintype.card V : ℝ)^3 / 27 :=
  (tripartiteGraph_cancellative label).edges_card_le_cube_div_twenty_seven

theorem tripartiteGraph_eq_realize {n : ℕ} (label : Fin n → Fin 3) :
    tripartiteGraph label = balancedTripartiteTemplate.realize label := by
  apply KGraph.ext
  ext e
  rw [(tripartiteGraph label).mem_edges_iff,
    balancedTripartiteTemplate.mem_realize_iff label e]
  simp only [tripartiteGraph, toPalette_clone, Palette.mem_clone]
  constructor
  · rintro ⟨t, ht, he⟩
    exact ⟨t, ht, (edgeGraph 3).toPalette_rainbow.clone label t
      (Palette.mem_clone.mpr ht), he⟩
  · rintro ⟨t, ht, _, he⟩
    exact ⟨t, ht, he⟩

theorem tripartiteGraph_uniformValue {n : ℕ} (label : Fin n → Fin 3) :
    (tripartiteGraph label).uniformValue =
      weightedValue (edgeGraph 3).toPalette (pushWeight label (uniformFinWeight n)) := by
  simpa only [tripartiteGraph, empiricalWeight_eq_pushWeight] using
    uniformValue_clone_fin (edgeGraph 3) label

/-- Arbitrarily labelled tripartite graphs of density tending to `2/9`
approach the canonical balanced three-part template in actual edit distance. -/
theorem tendsto_editDistance_tripartite_balanced
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) (hpos : ∀ j, 0 < N j)
    (label : ∀ j, Fin (N j) → Fin 3)
    (hnear : Tendsto (fun j => (tripartiteGraph (label j)).uniformValue)
      atTop (𝓝 (2 / 9 : ℝ))) :
    Tendsto (fun j => editDistance (tripartiteGraph (label j))
      (balancedTripartiteTemplate.realization (N j))) atTop (𝓝 0) := by
  have hw (j : ℕ) : IsProbabilityWeight (pushWeight (label j) (uniformFinWeight (N j))) :=
    (isProbabilityWeight_uniformFinWeight (hpos j)).pushWeight (label j)
  have hp (i : Fin 3) : Tendsto
      (fun j => pushWeight (label j) (uniformFinWeight (N j)) i) atTop (𝓝 (1 / 3 : ℝ)) :=
    tendsto_tripartite_weights_of_near_max _ hw
      (by simpa only [tripartiteGraph_uniformValue] using hnear) i
  have ht := balancedTripartiteTemplate.tendsto_editDistance_realize_of_proportions
    (by decide) hN label (fun j => balancedTripartiteTemplate.canonicalLabel (N j))
    hp (fun i => (balancedTripartiteTemplate.tendsto_canonicalLabel_proportions i).comp hN)
  simpa only [tripartiteGraph_eq_realize, FiniteWeightedTemplate.realization] using ht

end SingletonTransfer.Structure
