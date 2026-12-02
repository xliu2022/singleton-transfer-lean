module

public import SingletonTransfer.Density.WeightedPartiteRemoval

/-! Exact threshold transport through uniform, clone-partition and arbitrary
real-weight removal. All losses in the threshold are displayed. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer

namespace KGraph

open Regularity

/-- Genuine partite removal at one displayed tolerance pair. -/
def PartiteRemovalAt {k h : ℕ} (F : KGraph k (Fin h)) (a δ : ℝ) : Prop :=
  ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n → ∀ G : KGraph k (Σ _ : Fin h, Fin n),
    (∀ E ∈ G.edges, Crossing E) →
    ((partiteEmbeddingFunctions F G).card : ℝ) ≤ δ*(n : ℝ)^h →
    ∃ G₀ : KGraph k (Σ _ : Fin h, Fin n),
      G₀.edges ⊆ G.edges ∧ partiteEmbeddingFunctions F G₀ = ∅ ∧
        ((G.edges \ G₀.edges).card : ℝ) ≤ a*(n : ℝ)^k

end KGraph

namespace WeightedPartite

open scoped BigOperators Topology
open Filter Regularity Regularity.LocalVertices Regularity.UnaryPartition
  WeightedKernel Reduced.Sampling

attribute [local instance] Classical.propDecidable

def UniformRemovalAt {k h : ℕ} (F : KGraph k (Fin h)) (a δ : ℝ) : Prop :=
  ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
    ∀ R : Network k (Fin h) (Fin n), copyDensity F R (uniformWeight (Fin n)) ≤ δ →
      ∃ S : Network k (Fin h) (Fin n),
        (∀ e, S e ⊆ R e) ∧ copies F S = ∅ ∧ editCost R S (uniformWeight (Fin n)) ≤ a

def PartitionRemovalAt {k h : ℕ} (F : KGraph k (Fin h)) (a δ : ℝ) : Prop :=
  ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
    ∀ P : UnaryPartition (Fin n), ∀ R : Network k (Fin h) (Fin P.size),
      copyDensity F R P.labelMass ≤ δ →
        ∃ S : Network k (Fin h) (Fin P.size),
          (∀ e, S e ⊆ R e) ∧ copies F S = ∅ ∧ editCost R S P.labelMass ≤ a

def WeightedRemovalAt {k h : ℕ} (F : KGraph k (Fin h)) (a δ : ℝ) : Prop :=
  ∀ m : ℕ, ∀ μ : Fin m → ℝ, Palette.IsProbabilityWeight μ →
    ∀ R : Network k (Fin h) (Fin m), copyDensity F R μ ≤ δ →
      ∃ S : Network k (Fin h) (Fin m),
        (∀ e, S e ⊆ R e) ∧ copies F S = ∅ ∧ editCost R S μ ≤ a

/-- Actual graph-to-network conversion loses no copy tolerance. -/
theorem uniformRemovalAt_of_partiteRemovalAt {k h : ℕ} (F : KGraph k (Fin h))
    {a δ : ℝ} (hremove : KGraph.PartiteRemovalAt F a δ) : UniformRemovalAt F a δ := by
  obtain ⟨N, hN, hrun⟩ := hremove
  refine ⟨N, hN, ?_⟩
  intro n hn R hR
  have hnpos : 0 < n := hN.trans_le hn
  have hnorm : ((copies F R).card : ℝ)/(n : ℝ)^h ≤ δ := by
    simpa only [copyDensity, pi_uniformWeight, mass_uniform,
      Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] using hR
  have hcount : ((KGraph.partiteEmbeddingFunctions F
      (partiteGraph (V := fun _ : Fin h => Fin n) R)).card : ℝ) ≤ δ*(n : ℝ)^h := by
    rw [← card_copies_eq]
    exact (div_le_iff₀ (pow_pos (Nat.cast_pos.mpr hnpos) h)).mp hnorm
  obtain ⟨G, hG, hfree, hcost⟩ := hrun n hn
    (partiteGraph (V := fun _ : Fin h => Fin n) R)
    (fun _ he => crossing_of_mem_partiteGraph (V := fun _ : Fin h => Fin n) R he) hcount
  let S : Network k (Fin h) (Fin n) := fun e => hostRelation G e.val
  have hsub : ∀ e, S e ⊆ R e := hostRelations_subset R G hG
  have hgraph : partiteGraph (V := fun _ : Fin h => Fin n) S = G := by
    apply KGraph.ext
    exact partiteGraph_hostRelations R G hG
  have hSfree : copies F S = ∅ := by
    have ht := partiteEmbeddingFunctions_eq_image F S
    rw [hgraph, hfree] at ht
    exact Finset.image_eq_empty.mp ht.symm
  refine ⟨S, hsub, hSfree, ?_⟩
  rw [editCost_uniform, hgraph]
  exact (div_le_iff₀ (pow_pos (Nat.cast_pos.mpr hnpos) k)).mpr hcost

/-- Threshold pullback spends a factor `|E(F)|+1` in the deletion allowance. -/
theorem partitionRemovalAt_of_uniformRemovalAt {k h : ℕ} (F : KGraph k (Fin h))
    (hF : F.edges.Nonempty) {a δ : ℝ}
    (hremove : UniformRemovalAt F (a/((F.edges.card : ℝ)+1)) δ) :
    PartitionRemovalAt F a δ := by
  let θ : ℝ := 1/((F.edges.card : ℝ)+1)
  have he : (0 : ℝ) < F.edges.card := Nat.cast_pos.mpr hF.card_pos
  have hden : (0 : ℝ) < (F.edges.card : ℝ)+1 := by positivity
  have hθ : 0 < θ := div_pos zero_lt_one hden
  have hθone : θ < 1 := (div_lt_one hden).mpr (by linarith)
  have hbudget : (F.edges.card : ℝ)*θ < 1 := by
    rw [mul_one_div]
    exact (div_lt_one hden).mpr (by linarith)
  obtain ⟨N, hN, hrun⟩ := hremove
  refine ⟨N, hN, ?_⟩
  intro n hn P R hcopy
  let : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (hN.trans_le hn)
  have hclone : copyDensity F (clone R P.label) (uniformWeight (Fin n)) ≤ δ := by
    rw [copyDensity_clone_uniform]
    exact hcopy
  obtain ⟨S, _hS, hfree, hcost⟩ := hrun n hn (clone R P.label) hclone
  refine ⟨thresholdPullback P R S θ, thresholdPullback_subset P R S θ,
    thresholdPullback_free F P R S hθone hbudget hfree, ?_⟩
  apply (mul_le_mul_iff_right₀ hθ).mp
  exact (thresholdPullback_cost P R S θ).trans (by
    simpa only [θ, div_eq_mul_inv, one_mul, mul_comm] using hcost)

/-- Real-weight closure spends only a factor two in the copy tolerance. -/
theorem weightedRemovalAt_of_partitionRemovalAt {k h : ℕ} (F : KGraph k (Fin h))
    {a δ : ℝ} (hδ : 0 < δ) (hremove : PartitionRemovalAt F a δ) :
    WeightedRemovalAt F a (δ/2) := by
  obtain ⟨N, _hN, hrun⟩ := hremove
  intro m μ hμ R hcopy
  obtain ⟨n, labels, hn, hlim⟩ := exists_unary_weight_approximation μ hμ N
  let P : ∀ j : ℕ, UnaryPartition (Fin (n j)) := fun j => ⟨m, labels j⟩
  have hwlim : Tendsto (fun j => (P j).labelMass) atTop (𝓝 μ) := tendsto_pi_nhds.mpr hlim
  have hclim : Tendsto (fun j => copyDensity F R (P j).labelMass) atTop
      (𝓝 (copyDensity F R μ)) :=
    (continuous_copyDensity F R).continuousAt.tendsto.comp hwlim
  have hlt : copyDensity F R μ < δ := hcopy.trans_lt (half_lt_self hδ)
  have hevent : ∀ᶠ j : ℕ in atTop, copyDensity F R (P j).labelMass < δ :=
    hclim.eventually (Iio_mem_nhds hlt)
  have hrepair : ∀ᶠ j : ℕ in atTop, Repairable F R a (P j).labelMass := by
    filter_upwards [hevent] with j hj
    exact hrun (n j) (hn j).1 (P j) R hj.le
  exact (isClosed_repairable F R a).mem_of_tendsto hwlim hrepair

/-- The complete clone/weight conversion with its exact numerical losses. -/
theorem weightedRemovalAt_of_partiteRemovalAt {k h : ℕ} (F : KGraph k (Fin h))
    (hF : F.edges.Nonempty) {a δ : ℝ} (hδ : 0 < δ)
    (hremove : KGraph.PartiteRemovalAt F (a/((F.edges.card : ℝ)+1)) δ) :
    WeightedRemovalAt F a (δ/2) :=
  weightedRemovalAt_of_partitionRemovalAt F hδ
    (partitionRemovalAt_of_uniformRemovalAt F hF
      (uniformRemovalAt_of_partiteRemovalAt F hremove))

end WeightedPartite
end SingletonTransfer
