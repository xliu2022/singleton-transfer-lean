module

public import SingletonTransfer.Structure.TemplateStabilityForwardPartition
public import SingletonTransfer.Structure.CanonicalApproximationOfKernelLimit

/-!
# Forward template stability along a genuine kernel limit

A stable list for the forbidden family yields approximation by its joined
templates along every near-extremal target sequence whose homomorphism
densities converge to an actual measurable kernel. The kernel convergence
is explicit; no representation theorem for all finite limits is postulated.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure

open KGraph Hypergraphon MeasureTheory Filter
open scoped Topology

attribute [local instance] Classical.propDecidable

universe u v w
variable {k q t : ℕ} {ι : Type u} {C : ι → Type v}
  [Fintype ι] [Nonempty ι] [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]
  {Ω : Type w} [MeasurableSpace Ω]

/-- The forward fixed-template conclusion, for an actual near-extremal
sequence with a genuine kernel limit. The approximation is proved by
recovering its real finite partition and its real hom-free data core. -/
theorem StableRelativeTo.join_approximates_of_kernelLimit
    (F : ∀ i, KGraph k (C i)) (hF : ∀ i, (F i).edges.Nonempty) (hk : 3 ≤ k)
    (q : ℕ) (hq : forbiddenThreshold k C ≤ q)
    (M : OptimalJoinMasses q k (OrdinaryDensity.density F))
    {T : Fin t → FiniteWeightedTemplate k} (hT : StableRelativeTo F T)
    {N : ℕ → ℕ} (G : ∀ j, KGraph k (Fin (N j)))
    (hG : NearExtremal (fun _ : Unit => forbiddenGraph F hF hk q hq) N G)
    (W : Hypergraphon k Ω) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hlim : ∀ A : FiniteGraph k, Tendsto (fun j => finiteHomDensity A (G j))
      atTop (𝓝 (W.homDensity μ A.2))) :
    Tendsto (fun j => comparisonDistance
      (fun a => ((T a).join q M.dataMass M.rootMass M.data_pos M.root_pos M.sum_one).realization (N j))
      (G j)) atTop (𝓝 0) := by
  obtain ⟨r, rfl⟩ : ∃ r, k = r+3 := ⟨k-3, (Nat.sub_add_cancel hk).symm⟩
  obtain ⟨label, hroot, hdata, hD, hcore, hp, _, hedit⟩ :=
    canonicalApproximation_of_kernelLimit F hF hq M G hG W μ hlim
  have hpart := hT.approximates_partitionJoins (by omega)
    M.data_pos M.root_pos M.sum_one label
    (fun j => recoveredData F hF (G j) (label j)) hD
    (fun j => (hcore j).2) hp hG.1 hdata hroot
  have he : Tendsto (fun j => editDistance (G j) (recoveredJoin F hF (G j) (label j)))
      atTop (𝓝 0) :=
    squeeze_zero (fun _ => editDistance_nonneg _ _) (fun _ => editDistance_le_labeled _ _) hedit
  apply squeeze_zero (fun _ => comparisonDistance_nonneg _ _)
    (fun j => comparisonDistance_triangle
      (fun a => ((T a).join q M.dataMass M.rootMass M.data_pos M.root_pos M.sum_one).realization (N j))
      (G j) (recoveredJoin F hF (G j) (label j)) hT.1)
  simpa only [zero_add, recoveredJoin] using he.add hpart

end SingletonTransfer.Structure
