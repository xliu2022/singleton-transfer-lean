module

public import SingletonTransfer.Structure.StabilityForwardPartitions
public import SingletonTransfer.Structure.CanonicalApproximationOfKernelLimit

/-!
# Ordinary forward stability along genuine kernel limits

The input comparisons are arbitrary graphs at each data order.  They are
joined at the prescribed ambient order using `floor(b*N)` data vertices
and rounded root orders.  The comparisons are fixed before the sequence
and its kernel limit are supplied.  General kernel representation of every
finite limit is not asserted or hidden in this endpoint.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure

open KGraph Hypergraphon MeasureTheory ProbabilityTheory Filter
open scoped Topology
attribute [local instance] Classical.propDecidable

universe u v z
variable {r q t : ℕ} {ι : Type u} {C : ι → Type v}
  [Fintype ι] [Nonempty ι] [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]
  {Ω : Type z} [MeasurableSpace Ω]

def optimalJoinOrderScheme {α : ℝ}
    (M : OptimalJoinMasses q (r + 3) α) (hq : 0 < q) : KGraph.JoinOrderScheme q :=
  floorJoinOrderScheme q hq M.dataMass M.rootMass
    M.data_pos.le M.root_pos.le M.sum_one

/-- The prescribed comparison family obtained from an arbitrary data comparison family. -/
def joinedStabilityComparisons {α : ℝ}
    (M : OptimalJoinMasses q (r + 3) α) (hq : 0 < q)
    (T : (n : ℕ) → Fin t → KGraph (r + 3) (Fin n)) :
    (N : ℕ) → Fin t → KGraph (r + 3) (Fin N) :=
  JoinOrderScheme.comparisons (optimalJoinOrderScheme M hq) T

/-- Forward approximation for arbitrary comparison graphs, with the actual
kernel limit assumption kept explicit. -/
theorem tendsto_joinedStabilityComparisons_of_kernelLimit
    (F : ∀ i, KGraph (r + 3) (C i)) (hF : ∀ i, (F i).edges.Nonempty)
    (hq : forbiddenThreshold (r + 3) C ≤ q)
    (M : OptimalJoinMasses q (r + 3) (OrdinaryDensity.density F))
    (T : (n : ℕ) → Fin t → KGraph (r + 3) (Fin n)) (ht : 0 < t)
    (hT : ∀ (d : ℕ → ℕ) (B : ∀ j, KGraph (r + 3) (Fin (d j))),
      NearExtremal F d B →
      Tendsto (fun j => comparisonDistance (T (d j)) (B j)) atTop (nhds 0))
    {N : ℕ → ℕ} (G : ∀ j, KGraph (r + 3) (Fin (N j)))
    (hG : NearExtremal (fun _ : Unit => forbiddenGraph F hF (by omega) q hq) N G)
    (W : Hypergraphon (r + 3) Ω) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hlim : ∀ A : FiniteGraph (r + 3), Tendsto (fun j => finiteHomDensity A (G j))
      atTop (nhds (W.homDensity μ A.2)))
    (hqpos : 0 < q) :
    Tendsto (fun j => comparisonDistance (joinedStabilityComparisons M hqpos T (N j)) (G j))
      atTop (nhds 0) := by
  let S := optimalJoinOrderScheme M hqpos
  obtain ⟨label, hr, hd, hD, hcore, hp, _hJoinFree, hedit⟩ :=
    canonicalApproximation_of_kernelLimit F hF hq M G hG W μ hlim
  have hpart := approximates_partitionJoins_of_stabilityComparisons F hF T ht hT
    (proposition_2_3.{u, v, 0} F hF (by omega) q hq).1
    M.data_pos M.root_pos S
    (tendsto_floorJoinDataOrder_div M.data_pos.le)
    (fun i => tendsto_floorJoinRootOrder_div hqpos M.data_pos.le M.root_pos.le M.sum_one i)
    label (fun j => recoveredData F hF (G j) (label j))
    hD (fun j => (hcore j).2) hp hG.1 hd hr
  have hdist : Tendsto (fun j => editDistance (G j) (recoveredJoin F hF (G j) (label j)))
      atTop (nhds 0) :=
    squeeze_zero (fun _ => editDistance_nonneg _ _) (fun _ => editDistance_le_labeled _ _) hedit
  apply squeeze_zero (fun _ => comparisonDistance_nonneg _ _)
    (fun j => comparisonDistance_triangle (joinedStabilityComparisons M hqpos T (N j))
      (G j) (recoveredJoin F hF (G j) (label j)) ht)
  simpa only [zero_add, joinedStabilityComparisons, S, recoveredJoin] using hdist.add hpart

/-- A single prescribed family of `t` comparisons works for every near-extremal
sequence having an actual kernel limit.  The family is chosen independently
of that sequence, the kernel, and its probability measure. -/
theorem exists_stabilityComparisons_for_kernelLimits
    (F : ∀ i, KGraph (r + 3) (C i)) (hF : ∀ i, (F i).edges.Nonempty)
    (hq : forbiddenThreshold (r + 3) C ≤ q)
    (M : OptimalJoinMasses q (r + 3) (OrdinaryDensity.density F))
    (hstable : StableWith F t) :
    ∃ U : (N : ℕ) → Fin t → KGraph (r + 3) (Fin N),
      ∀ (N : ℕ → ℕ) (G : ∀ j, KGraph (r + 3) (Fin (N j))),
        NearExtremal (fun _ : Unit => forbiddenGraph F hF (by omega) q hq) N G →
        ∀ (W : Hypergraphon (r + 3) Ω) (μ : Measure Ω) [IsProbabilityMeasure μ],
          (∀ A : FiniteGraph (r + 3), Tendsto (fun j => finiteHomDensity A (G j))
            atTop (nhds (W.homDensity μ A.2))) →
          Tendsto (fun j => comparisonDistance (U (N j)) (G j)) atTop (nhds 0) := by
  obtain ⟨ht, T, hT⟩ := hstable
  have hqpos : 0 < q := lt_of_lt_of_le (by omega : 0 < r + 3)
    (proposition_2_3.{u, v, 0} F hF (by omega) q hq).1
  refine ⟨joinedStabilityComparisons M hqpos T, ?_⟩
  intro N G hG W μ hμ hlim
  exact tendsto_joinedStabilityComparisons_of_kernelLimit F hF hq M T ht hT
    G hG W μ hlim hqpos

end SingletonTransfer.Structure
