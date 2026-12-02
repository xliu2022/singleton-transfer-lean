module

public import SingletonTransfer.Density.UniformRankThreeUpper
public import SingletonTransfer.Theorems.UniformPaletteTransfer

/-!
# The full uniform rank-three finite-family-to-single-graph transfer

The computed output graph and computed threshold already have the exact
palette-capacity transformation. The unconditional actual uniform density
characterization now identifies both capacities with the corresponding
uniform Turán densities, completing this transfer in rank three.
-/

@[expose] public section

namespace SingletonTransfer.UniformPaletteTransfer

universe u v

variable {ι : Type u} [Fintype ι] [Nonempty ι] {V : ι → Type v}
  [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

/-- The computed single rank-three graph has exactly the polynomial
transformation of the original family's actual uniform Turán density. -/
theorem uniformDensity_effectiveGraph_eq_phi_rankThree
    (F : ∀ i, KGraph 3 (V i)) (hF : ∀ i, (F i).edges.Nonempty)
    (q : ℕ) (hq : computedThreshold 3 V ≤ q) :
    UniformDensity.density (fun _ : Unit => effectiveGraph F hF (by decide) q hq) =
      phi q 3 (UniformDensity.density F) := by
  rw [UniformDensity.density_eq_deficientCapacity_rankThree _
    (fun _ => effectiveGraph_edges_nonempty F hF (by decide) q hq),
    UniformDensity.density_eq_deficientCapacity_rankThree F hF]
  exact deficientCapacity_effectiveGraph_eq_phi F hF (by decide) q hq

/-- The threshold, actual output graph, structural dichotomy and exact
uniform density transformation are all supplied by the finite input. -/
theorem effective_uniform_rankThree_transfer
    (F : ∀ i, KGraph 3 (V i)) (hF : ∀ i, (F i).edges.Nonempty)
    (q : ℕ) (hq : computedThreshold 3 V ≤ q) :
    let H := effectiveGraph F hF (by decide) q hq
    H.edges.Nonempty ∧
      UniformDensity.density (fun _ : Unit => H) = phi q 3 (UniformDensity.density F) ∧
      KGraph.rootFaceDichotomy F H q := by
  exact ⟨effectiveGraph_edges_nonempty F hF (by decide) q hq,
    uniformDensity_effectiveGraph_eq_phi_rankThree F hF q hq,
    (effective_uniform_palette_transfer.{u, v, 0} F hF (by decide) q hq).2.2.1⟩

end SingletonTransfer.UniformPaletteTransfer
