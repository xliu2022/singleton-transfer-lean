module

public import SingletonTransfer.Structure.CanonicalApproximationOfKernelLimit
public import SingletonTransfer.Structure.FiniteRecoveryProperty

/-!
# The finite epsilon conclusion along a genuine kernel limit

This endpoint keeps the kernel convergence assumption visible.  Its output
uses actual partitions, actual data cores and actual unordered edit counts.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure

open KGraph Hypergraphon MeasureTheory ProbabilityTheory Filter
open scoped Topology
attribute [local instance] Classical.propDecidable

universe u v w
variable {r q : ℕ} {ι : Type u} {C : ι → Type v}
  [Fintype ι] [Nonempty ι] [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]
  {Ω : Type w} [MeasurableSpace Ω]

/-- Every positive finite error is eventually attained, with raw part-size
and edge-edit bounds, along any near-extremal sequence with a genuine kernel limit. -/
theorem eventually_finiteCanonicalApproximation_of_kernelLimit
    (F : ∀ i, KGraph (r + 3) (C i)) (hF : ∀ i, (F i).edges.Nonempty)
    (hq : forbiddenThreshold (r + 3) C ≤ q)
    (M : OptimalJoinMasses q (r + 3) (OrdinaryDensity.density F))
    {N : ℕ → ℕ} (G : (j : ℕ) → KGraph (r + 3) (Fin (N j)))
    (hG : NearExtremal (fun _ : Unit => forbiddenGraph F hF (by omega) q hq) N G)
    (W : Hypergraphon (r + 3) Ω) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hlim : ∀ A : FiniteGraph (r + 3), Tendsto (fun j => finiteHomDensity A (G j))
      atTop (nhds (W.homDensity μ A.2))) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      FiniteCanonicalApproximation F (forbiddenGraph F hF (by omega) q hq)
        q (OrdinaryDensity.density F) M.dataMass M.rootMass ε (G j) := by
  obtain ⟨label, hroot, hdata, _hdataOrder, hcore, hdensity, hfree, hedit⟩ :=
    canonicalApproximation_of_kernelLimit F hF hq M G hG W μ hlim
  exact eventually_finiteCanonicalApproximation F
    (forbiddenGraph F hF (by omega) q hq)
    (OrdinaryDensity.density F) M.dataMass M.rootMass N G label
    (fun j => recoveredData F hF (G j) (label j))
    (fun j => (hcore j).1) (fun j => (hcore j).2)
    hfree hG.1 hroot hdata hedit hdensity

end SingletonTransfer.Structure
