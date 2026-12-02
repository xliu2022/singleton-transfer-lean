module

public import SingletonTransfer.Theorems.VertexPairObstruction
public import SingletonTransfer.Palette.VertexPairCatalogueReceiving

/-!
# The vertex-pair finite-family-to-single-graph capacity identity

The guard theorem supplies one finite catalogue cutoff valid for every
target palette. The resulting actual compiled graph has exactly the
coordinate-degree capacity of the full root class. The cutoff existence
is proved here; it is not an extra hypothesis or an executable bound.
-/

@[expose] public section

namespace SingletonTransfer.VertexPairPaletteTransfer

open Palette

universe u v
variable {h q : ℕ} {ι : Type u} {V : ι → Type v}
  [Fintype ι] [Nonempty ι] [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

theorem q_ge_five (hh : 1 ≤ h) (hq : 2 ^ 100 * h ^ 8 ≤ q) : 5 ≤ q := by
  exact_mod_cast (by norm_num : (5 : ℝ) ≤ 2 ^ 100).trans (shadowSelector_q_bounds hh hq).1

theorem exists_deficientCoordinateCapacity_graph_eq_phi
    (F : ∀ i, KGraph 3 (V i)) (hF : ∀ i, (F i).edges.Nonempty)
    (hsize : ∀ i, (Fintype.card (V i)).choose 2 ≤ h)
    (hh : 1 ≤ h) (hq : 2 ^ 100 * h ^ 8 ≤ q) :
    ∃ b : ℕ,
      deficientCoordinateCapacity (FaceFamily.palette
        (fun _ : Unit => graph F hF hsize hh hq b)) =
          phi q 3 (deficientCoordinateCapacity (FaceFamily.palette F)) := by
  have hq5 := q_ge_five hh hq
  obtain ⟨b, hreceive⟩ := exists_vertexPair_catalogue_receiving_bound.{max u v,0,0}
    (FaceFamily.palette F) (FaceFamily.palette_tuples_nonempty F hF)
    (FaceFamily.palette_rainbow F) q hq5 h
    (fun j => (FaceFamily.card_color F j).trans_le (hsize j.1))
  refine ⟨b, ?_⟩
  have hcap : deficientCoordinateCapacity (FaceFamily.palette
      (fun _ : Unit => graph F hF hsize hh hq b)) =
      rootCoordinateCapacity (FaceFamily.palette F) q := by
    apply le_antisymm
    · apply FinitePalette.coordinateDegreeCapacity_le (deficientModels_nonempty _
        (FaceFamily.palette_tuples_nonempty _
          (fun _ => graph_edges_nonempty F hF hsize hh hq b)))
      intro P hP
      by_contra hle
      obtain ⟨f⟩ := hreceive (Fin P.order) P.palette (lt_of_not_ge hle)
      exact FaceFamily.not_colouring_of_deficient
        (fun _ : Unit => graph F hF hsize hh hq b) hP ()
        ⟨(graph_colouring F hF hsize hh hq b).postcomp f⟩
    · apply FinitePalette.coordinateDegreeCapacity_le
        (rootModels_nonempty (FaceFamily.palette F) q (FaceFamily.palette_tuples_nonempty F hF))
      intro P hP
      exact coordinateDegreeCapacity_le_deficientCoordinateCapacity
        (graph_deficient_of_rootClass F hF hsize hh hq b P.palette hP)
  rw [hcap]
  exact rootCoordinateCapacity_eq_phi (FaceFamily.palette F) q hq5
    (FaceFamily.palette_tuples_nonempty F hF)

end SingletonTransfer.VertexPairPaletteTransfer
