module

public import SingletonTransfer.Theorems.VertexPairPaletteTransfer
public import SingletonTransfer.Density.VertexPairUpper

/-!
# The full vertex-pair density transformation

For the explicit parameter threshold, a genuine single finite 3-graph
has exactly the prescribed transformation of the input family's actual
vertex-pair Turán density, together with the full root-face dichotomy.
Its finite construction is executable once the catalogue cutoff is
given; this module proves existence of a sufficient cutoff.
-/

@[expose] public section

namespace SingletonTransfer.VertexPairPaletteTransfer

universe u v
variable {h q : ℕ} {ι : Type u} {V : ι → Type v}
  [Fintype ι] [Nonempty ι] [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

theorem exists_vertexPair_transfer_cutoff
    (F : ∀ i, KGraph 3 (V i)) (hF : ∀ i, (F i).edges.Nonempty)
    (hsize : ∀ i, (Fintype.card (V i)).choose 2 ≤ h)
    (hh : 1 ≤ h) (hq : 2 ^ 100 * h ^ 8 ≤ q) :
    ∃ b : ℕ, let H := graph F hF hsize hh hq b
      H.edges.Nonempty ∧
        VertexPairDensity.density (fun _ : Unit => H) = phi q 3 (VertexPairDensity.density F) ∧
        KGraph.rootFaceDichotomy F H q := by
  obtain ⟨b, hb⟩ := exists_deficientCoordinateCapacity_graph_eq_phi F hF hsize hh hq
  refine ⟨b, graph_edges_nonempty F hF hsize hh hq b, ?_, graph_dichotomy F hF hsize hh hq b⟩
  rw [VertexPairDensity.density_eq_deficientCoordinateCapacity _
    (fun _ => graph_edges_nonempty F hF hsize hh hq b),
    VertexPairDensity.density_eq_deficientCoordinateCapacity F hF]
  exact hb

/-- No repair, regularity, reduced-model, or selector premise remains in
this exact original-host density theorem. -/
theorem exists_vertexPair_transfer
    (F : ∀ i, KGraph 3 (V i)) (hF : ∀ i, (F i).edges.Nonempty)
    (hsize : ∀ i, (Fintype.card (V i)).choose 2 ≤ h)
    (hh : 1 ≤ h) (hq : 2 ^ 100 * h ^ 8 ≤ q) :
    ∃ n : ℕ, ∃ H : KGraph 3 (Fin n), H.edges.Nonempty ∧
      VertexPairDensity.density (fun _ : Unit => H) = phi q 3 (VertexPairDensity.density F) ∧
      KGraph.rootFaceDichotomy F H q := by
  obtain ⟨b, hb⟩ := exists_vertexPair_transfer_cutoff F hF hsize hh hq
  exact ⟨order F hF hsize hh hq b, graph F hF hsize hh hq b, hb⟩

omit [Nonempty ι] [∀ i, DecidableEq (V i)] in
def colourBound (V : ι → Type v) [∀ i, Fintype (V i)] : ℕ :=
  max 3 (Finset.univ.sup (fun i => (Fintype.card (V i)).choose 2))

omit [Nonempty ι] [∀ i, DecidableEq (V i)] in
def computedThreshold (V : ι → Type v) [∀ i, Fintype (V i)] : ℕ :=
  2 ^ 100 * colourBound V ^ 8

/-- The finite input itself supplies the explicit parameter threshold. -/
theorem vertexPair_transfer
    (F : ∀ i, KGraph 3 (V i)) (hF : ∀ i, (F i).edges.Nonempty)
    (q : ℕ) (hq : computedThreshold V ≤ q) :
    ∃ n : ℕ, ∃ H : KGraph 3 (Fin n), H.edges.Nonempty ∧
      VertexPairDensity.density (fun _ : Unit => H) = phi q 3 (VertexPairDensity.density F) ∧
      KGraph.rootFaceDichotomy F H q :=
  exists_vertexPair_transfer F hF
    (fun i => (Finset.le_sup (f := fun i => (Fintype.card (V i)).choose 2)
      (Finset.mem_univ i)).trans (le_max_right 3 _))
    (by omega) hq

end SingletonTransfer.VertexPairPaletteTransfer
