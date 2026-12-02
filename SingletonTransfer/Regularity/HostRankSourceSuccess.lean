module

public import SingletonTransfer.Regularity.RankSourceSuccess
public import SingletonTransfer.Regularity.HostRankThreeSourceSuccess

/-!
# Successful arbitrary-rank source repair on the original host

The same actual terminal source is extended by the original source off
the represented crossing assignments. Its original-host edit mass is at
most the total average family budget, with no class-count or rank loss.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open scoped BigOperators
open PartiteComplex FacePartition VertexRefinement WeightedKernel Reduced.Sampling

universe u v w

attribute [local instance] Classical.propDecidable

/-- A successful actual face-source repair supplies one actual full-host
source, preserving the original outside the crossing image and regular on
every nonempty boundary of the same lower hierarchy, with true edit mass
at most the prescribed budget. -/
theorem RankSourceSuccess.exists_host_source
    {I : Type u} [Fintype I] [LinearOrder I] {V : I → Type v}
    [∀ i, Fintype (V i)] {Host : Type w} [Fintype Host] [DecidableEq Host]
    {a : ℕ → ℕ} {k c q n : ℕ} {γ ν : ℝ}
    (P : Labeling V (k - 1) a) (H : Finset Host → Fin c) (ι : Sigma V ↪ Host)
    (hsize : ∀ i, Fintype.card (V i) = n) (hν : 0 ≤ ν)
    (hs : RankSourceSuccess P (hostFaceSource (fun E => H (E.image ι))) q γ ν n) :
    ∃ H' : Finset Host → Fin c,
      (∀ E, (¬ ∃ x : Σ e : Face k I, LocalVertices V e.val,
        embeddedAssignmentEdge ι x = E) → H' E = H E) ∧
      (∀ (e : Face k I) p, (relation P p e.val).Nonempty → ∀ j,
        RegularOn ((relation P p e.val).filter
          (fun x => H' ((LocalVertices.toEdge x).image ι) = j))
          (relation P p e.val) (FaceTest q e)
          (relativeDensity ((relation P p e.val).filter
            (fun x => H' ((LocalVertices.toEdge x).image ι) = j))
            (relation P p e.val)) γ) ∧
      (∑ E ∈ changedLabels H H', hostEdgeWeight k E) ≤ ν := by
  obtain ⟨g, hregular, hedit⟩ := hs
  refine ⟨liftFaceSource H ι g, ?_, ?_,
    sum_hostEdgeWeight_liftFaceSource_le_of_total_budget ι H g hsize hν hedit⟩
  · exact fun E hE => liftFaceSource_eq_of_no_assignment H ι g E hE
  · intro e p hp j
    simpa only [liftFaceSource_apply] using hregular e p hp j


end SingletonTransfer.Regularity.ComplexPartition
