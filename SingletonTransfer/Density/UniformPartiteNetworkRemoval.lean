module

public import SingletonTransfer.Density.PartiteNetwork
public import SingletonTransfer.Density.HypergraphRemoval

/-! Genuine uniform network removal, with exact actual graph/copy conversions. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.WeightedPartite

open scoped BigOperators
open Regularity Regularity.LocalVertices WeightedKernel Reduced.Sampling

attribute [local instance] Classical.propDecidable

/-- The proved partite hypergraph theorem removes actual uniform face-network
copies with the exact normalized local-assignment deletion cost. -/
theorem exists_uniform_network_removal {k h : ℕ} (F : KGraph k (Fin h))
    (hpartite : KGraph.PartiteRemoval F) {a : ℝ} (ha : 0 < a) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
      ∀ R : Network k (Fin h) (Fin n), copyDensity F R (uniformWeight (Fin n)) ≤ δ →
        ∃ S : Network k (Fin h) (Fin n),
          (∀ e, S e ⊆ R e) ∧ copies F S = ∅ ∧ editCost R S (uniformWeight (Fin n)) ≤ a := by
  obtain ⟨δ, hδ, N₀, hrun⟩ := hpartite a ha
  refine ⟨δ, hδ, max N₀ 1, (by omega), ?_⟩
  intro n hn R hR
  have hnpos : 0 < n := (show 0 < max N₀ 1 by omega).trans_le hn
  have hnorm : ((copies F R).card : ℝ) / (n : ℝ)^h ≤ δ := by
    simpa only [copyDensity, pi_uniformWeight, mass_uniform,
      Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] using hR
  have hcount : ((KGraph.partiteEmbeddingFunctions F
      (partiteGraph (V := fun _ : Fin h => Fin n) R)).card : ℝ) ≤ δ * (n : ℝ)^h := by
    rw [← card_copies_eq]
    exact (div_le_iff₀ (pow_pos (Nat.cast_pos.mpr hnpos) h)).mp hnorm
  obtain ⟨G, hG, hfree, hcost⟩ := hrun n ((Nat.le_max_left _ _).trans hn)
    (partiteGraph (V := fun _ : Fin h => Fin n) R)
    (fun _ he => crossing_of_mem_partiteGraph (V := fun _ : Fin h => Fin n) R he) hcount
  let S : Network k (Fin h) (Fin n) := fun e => hostRelation G e.val
  have hsub : ∀ e, S e ⊆ R e := hostRelations_subset R G hG
  have hgraph : partiteGraph (V := fun _ : Fin h => Fin n) S = G := by
    apply KGraph.ext
    exact partiteGraph_hostRelations R G hG
  have hSfree : copies F S = ∅ := by
    have h := partiteEmbeddingFunctions_eq_image F S
    rw [hgraph, hfree] at h
    exact Finset.image_eq_empty.mp h.symm
  refine ⟨S, hsub, hSfree, ?_⟩
  rw [editCost_uniform, hgraph]
  exact (div_le_iff₀ (pow_pos (Nat.cast_pos.mpr hnpos) k)).mpr hcost

/-- Uniform network removal is unconditional for every hypergraph rank at
least three and every target having an actual edge. -/
theorem exists_uniform_network_removal_unconditional {k h : ℕ}
    (F : KGraph k (Fin h)) (hk : 3 ≤ k) (hF : F.edges.Nonempty)
    {a : ℝ} (ha : 0 < a) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
      ∀ R : Network k (Fin h) (Fin n), copyDensity F R (uniformWeight (Fin n)) ≤ δ →
        ∃ S : Network k (Fin h) (Fin n),
          (∀ e, S e ⊆ R e) ∧ copies F S = ∅ ∧ editCost R S (uniformWeight (Fin n)) ≤ a :=
  exists_uniform_network_removal F (KGraph.partiteRemoval F hk hF) ha

end SingletonTransfer.WeightedPartite
