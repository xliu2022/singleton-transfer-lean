module

public import SingletonTransfer.Structure.SamplingKernelRelabel
public import SingletonTransfer.Structure.SamplingFreeKernel
public import SingletonTransfer.Hypergraph.SourceCopyTransport

/-! # A genuine kernel limit of a near-extremal sequence is free and extremal -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.Hypergraphon

open KGraph Filter MeasureTheory
open scoped Topology

universe u v w
variable {k : ℕ} {Ω : Type u} [MeasurableSpace Ω]
  {ι : Type v} {C : ι → Type w}
  [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]

/-- This proves the properties of a supplied genuine kernel limit; it makes
no assumption that every abstract limit has such a representation. -/
theorem kernel_limit_extremal (W : Hypergraphon k Ω) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : ∀ i, KGraph k (C i)) {N : ℕ → ℕ}
    (G : (j : ℕ) → KGraph k (Fin (N j))) (hG : NearExtremal F N G)
    (hlim : ∀ A : FiniteGraph k, Tendsto (fun j => finiteHomDensity A (G j))
      atTop (nhds (W.homDensity μ A.2))) :
    (∀ i, W.homDensity μ (F i) = 0) ∧ W.edgeDensity μ = OrdinaryDensity.density F := by
  constructor
  · intro i
    let e := Fintype.equivFin (C i)
    let A : FiniteGraph k := ⟨Fintype.card (C i), (F i).relabel e⟩
    have hz := tendsto_finiteHomDensity_zero_of_free A N G hG.1
      (fun j => (free_relabel_source (F i) e (G j)).mpr (hG.2.1 j i))
    have he := tendsto_nhds_unique (hlim A) hz
    change W.homDensity μ ((F i).relabel e) = 0 at he
    rwa [W.homDensity_relabel] at he
  · have ht := hlim (edgeTest k)
    simp only [finiteHomDensity_edgeTest] at ht
    have he := tendsto_nhds_unique ht hG.2.2
    change W.homDensity μ (edgeGraph k) = _ at he
    rwa [W.homDensity_edgeGraph] at he

end SingletonTransfer.Structure.Hypergraphon
