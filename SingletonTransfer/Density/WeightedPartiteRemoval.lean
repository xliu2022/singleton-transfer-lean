module

public import SingletonTransfer.Density.PartitionPartiteRemoval
public import SingletonTransfer.Density.PartiteNetworkContinuity
public import SingletonTransfer.Regularity.UnaryWeightApproximation

/-!
# Genuine weighted partite hypergraph removal

The threshold is fixed before the number of colours, their arbitrary real
probability weights, and every actual local edge relation. Uniform clone
removal is pulled back by conditional density thresholds. Actual finite
clone partitions approximate all real weights; finite closed repair choices
retain an actual copy-free subnetwork in the limit.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.WeightedPartite

open Filter
open scoped Topology
open Regularity Regularity.UnaryPartition

/-- Actual weighted removal with one common finite probability space in all
pattern parts. The deletion allowance is for the sum over every edge-part. -/
def WeightedRemoval {k h : ℕ} (F : KGraph k (Fin h)) : Prop :=
  ∀ a : ℝ, 0 < a → ∃ δ : ℝ, 0 < δ ∧
    ∀ m : ℕ, ∀ μ : Fin m → ℝ, Palette.IsProbabilityWeight μ →
      ∀ R : Network k (Fin h) (Fin m), copyDensity F R μ ≤ δ →
        ∃ S : Network k (Fin h) (Fin m),
          (∀ e, S e ⊆ R e) ∧ copies F S = ∅ ∧ editCost R S μ ≤ a

/-- Full weighted partite removal for every rank at least three, retaining
all source vertices and allowing atoms of zero real weight. -/
theorem weightedRemoval {k h : ℕ} (F : KGraph k (Fin h))
    (hk : 3 ≤ k) (hF : F.edges.Nonempty) : WeightedRemoval F := by
  intro a ha
  obtain ⟨δ, hδ, N, _hN, hrun⟩ := exists_partition_network_removal F hk hF ha
  refine ⟨δ/2, half_pos hδ, ?_⟩
  intro m μ hμ R hcopy
  obtain ⟨n, labels, hn, hlim⟩ := exists_unary_weight_approximation μ hμ N
  let P : ∀ j : ℕ, UnaryPartition (Fin (n j)) := fun j => ⟨m, labels j⟩
  have hwlim : Tendsto (fun j => (P j).labelMass) atTop (𝓝 μ) :=
    tendsto_pi_nhds.mpr hlim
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

end SingletonTransfer.WeightedPartite
