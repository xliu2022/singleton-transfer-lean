module

public import SingletonTransfer.Density.UniformPaletteLower
public import SingletonTransfer.Theorems.UniformPaletteTransfer

/-!
# Uniform-density lower bounds for the computed single forbidden graph

The completed capacity identity and the actual random-colouring lower bound
give a standard uniform-density lower bound for the computable output graph.
The density-to-capacity upper bound is a separate regularity theorem.
-/

@[expose] public section

namespace SingletonTransfer.UniformPaletteTransfer

universe u v
variable {k q : ℕ} {ι : Type u} {V : ι → Type v}
  [Fintype ι] [Nonempty ι] [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

/-- The original root-class capacity is realized below the actual uniform
density of the computed single forbidden graph. -/
theorem rootClassCapacity_le_density_effectiveGraph
    (F : ∀ i, KGraph k (V i)) (hF : ∀ i, (F i).edges.Nonempty)
    (hk : 3 ≤ k) (q : ℕ) (hq : computedThreshold k V ≤ q) :
    Palette.rootClassCapacity (Palette.FaceFamily.palette F) q ≤
      UniformDensity.density (fun _ : Unit => effectiveGraph F hF hk q hq) := by
  rw [← deficientCapacity_effectiveGraph_eq_rootClassCapacity F hF hk q hq]
  exact UniformDensity.deficientCapacity_le_density _
    (fun _ => effectiveGraph_edges_nonempty F hF hk q hq) (by omega)

/-- The polynomial in the input palette capacity is a certified lower bound
for the actual uniform density of the computed single output. -/
theorem phi_deficientCapacity_le_density_effectiveGraph
    (F : ∀ i, KGraph k (V i)) (hF : ∀ i, (F i).edges.Nonempty)
    (hk : 3 ≤ k) (q : ℕ) (hq : computedThreshold k V ≤ q) :
    phi q k (Palette.deficientCapacity (Palette.FaceFamily.palette F)) ≤
      UniformDensity.density (fun _ : Unit => effectiveGraph F hF hk q hq) := by
  rw [← deficientCapacity_effectiveGraph_eq_phi F hF hk q hq]
  exact UniformDensity.deficientCapacity_le_density _
    (fun _ => effectiveGraph_edges_nonempty F hF hk q hq) (by omega)

end SingletonTransfer.UniformPaletteTransfer
