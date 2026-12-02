module

public import SingletonTransfer.Density.UniformUpper
public import SingletonTransfer.Theorems.UniformPaletteTransfer

/-!
# The full uniform finite-family-to-single-graph transfer

The computed output graph has the exact palette-capacity transformation.
The unconditional all-rank uniform density characterization identifies
both capacities with the actual uniform Turán densities. Thus the finite
input supplies the threshold, the actual output graph, the structural
dichotomy and the exact density formula, without geometric assumptions.
-/

@[expose] public section

namespace SingletonTransfer.UniformPaletteTransfer

universe u v

variable {k : ℕ} {ι : Type u} [Fintype ι] [Nonempty ι] {V : ι → Type v}
  [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

/-- The computed single graph has exactly the prescribed polynomial
transformation of the original family's full uniform Turán density. -/
theorem uniformDensity_effectiveGraph_eq_phi
    (F : ∀ i, KGraph k (V i)) (hF : ∀ i, (F i).edges.Nonempty) (hk : 3 ≤ k)
    (q : ℕ) (hq : computedThreshold k V ≤ q) :
    UniformDensity.density (fun _ : Unit => effectiveGraph F hF hk q hq) =
      phi q k (UniformDensity.density F) := by
  rw [UniformDensity.density_eq_deficientCapacity _
    (fun _ => effectiveGraph_edges_nonempty F hF hk q hq) hk,
    UniformDensity.density_eq_deficientCapacity F hF hk]
  exact deficientCapacity_effectiveGraph_eq_phi F hF hk q hq

/-- For every allowed uniformity, the finite input supplies an actual
single graph with the exact uniform density formula and root-face dichotomy. -/
theorem effective_uniform_transfer
    (F : ∀ i, KGraph k (V i)) (hF : ∀ i, (F i).edges.Nonempty) (hk : 3 ≤ k)
    (q : ℕ) (hq : computedThreshold k V ≤ q) :
    let H := effectiveGraph F hF hk q hq
    H.edges.Nonempty ∧
      UniformDensity.density (fun _ : Unit => H) = phi q k (UniformDensity.density F) ∧
      KGraph.rootFaceDichotomy F H q := by
  exact ⟨effectiveGraph_edges_nonempty F hF hk q hq,
    uniformDensity_effectiveGraph_eq_phi F hF hk q hq,
    (effective_uniform_palette_transfer.{u, v, 0} F hF hk q hq).2.2.1⟩

end SingletonTransfer.UniformPaletteTransfer
