module

public import SingletonTransfer.Palette.EffectiveVertexPairCatalogue
public import SingletonTransfer.Theorems.VertexPairTransfer

/-! The complete executable vertex-pair transfer. Both the catalogue
cutoff and its compiled single hypergraph are computed from the finite
input. All actual-host density and root-face conclusions are proved. -/

@[expose] public section

namespace SingletonTransfer.VertexPairPaletteTransfer
open Palette
universe u v
variable {h q : ℕ} {ι : Type u} {V : ι → Type v}
  [Fintype ι] [Nonempty ι] [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

def effectiveCutoff (F : ∀ i, KGraph 3 (V i))
    (hh : 1 ≤ h) (hq : 2^100*h^8 ≤ q) : ℕ :=
  effectiveVertexPairCatalogueBound (FaceFamily.palette F) q (q_ge_five hh hq) h

def effectiveOrder (F : ∀ i, KGraph 3 (V i)) (hF : ∀ i, (F i).edges.Nonempty)
    (hsize : ∀ i, (Fintype.card (V i)).choose 2 ≤ h)
    (hh : 1 ≤ h) (hq : 2^100*h^8 ≤ q) : ℕ :=
  order F hF hsize hh hq (effectiveCutoff F hh hq)

def effectiveGraph (F : ∀ i, KGraph 3 (V i)) (hF : ∀ i, (F i).edges.Nonempty)
    (hsize : ∀ i, (Fintype.card (V i)).choose 2 ≤ h)
    (hh : 1 ≤ h) (hq : 2^100*h^8 ≤ q) :
    KGraph 3 (Fin (effectiveOrder F hF hsize hh hq)) :=
  graph F hF hsize hh hq (effectiveCutoff F hh hq)

theorem effectiveCutoff_capacity_spec
    (F : ∀ i, KGraph 3 (V i)) (hF : ∀ i, (F i).edges.Nonempty)
    (hsize : ∀ i, (Fintype.card (V i)).choose 2 ≤ h)
    (hh : 1 ≤ h) (hq : 2^100*h^8 ≤ q) :
    deficientCoordinateCapacity (FaceFamily.palette
      (fun _ : Unit => effectiveGraph F hF hsize hh hq)) =
        phi q 3 (deficientCoordinateCapacity (FaceFamily.palette F)) := by
  have hq5 := q_ge_five hh hq
  have hreceive := effectiveVertexPairCatalogueBound_spec.{max u v,0,0}
    (FaceFamily.palette F) (FaceFamily.palette_tuples_nonempty F hF)
    (FaceFamily.palette_rainbow F) q hq5 h
    (fun j => (FaceFamily.card_color F j).trans_le (hsize j.1))
  let b := effectiveCutoff F hh hq
  have hcap : deficientCoordinateCapacity (FaceFamily.palette
      (fun _ : Unit => graph F hF hsize hh hq b)) = rootCoordinateCapacity (FaceFamily.palette F) q := by
    apply le_antisymm
    · apply FinitePalette.coordinateDegreeCapacity_le (deficientModels_nonempty _
        (FaceFamily.palette_tuples_nonempty _ (fun _ => graph_edges_nonempty F hF hsize hh hq b)))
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
  exact hcap.trans (rootCoordinateCapacity_eq_phi (FaceFamily.palette F) q hq5
    (FaceFamily.palette_tuples_nonempty F hF))

/-- The actual computed single graph has exactly the transformed density
and retains the full root-face dichotomy for all input vertices. -/
theorem effectiveGraph_spec
    (F : ∀ i, KGraph 3 (V i)) (hF : ∀ i, (F i).edges.Nonempty)
    (hsize : ∀ i, (Fintype.card (V i)).choose 2 ≤ h)
    (hh : 1 ≤ h) (hq : 2^100*h^8 ≤ q) :
    let H := effectiveGraph F hF hsize hh hq
    H.edges.Nonempty ∧
      VertexPairDensity.density (fun _ : Unit => H) = phi q 3 (VertexPairDensity.density F) ∧
      KGraph.rootFaceDichotomy F H q := by
  have hH : (effectiveGraph F hF hsize hh hq).edges.Nonempty :=
    graph_edges_nonempty F hF hsize hh hq (effectiveCutoff F hh hq)
  refine ⟨hH,?_,graph_dichotomy F hF hsize hh hq (effectiveCutoff F hh hq)⟩
  rw [VertexPairDensity.density_eq_deficientCoordinateCapacity _ (fun _ => hH),
    VertexPairDensity.density_eq_deficientCoordinateCapacity F hF]
  exact effectiveCutoff_capacity_spec F hF hsize hh hq

omit [Nonempty ι] [∀ i, DecidableEq (V i)] in
theorem computed_colour_size (i : ι) : (Fintype.card (V i)).choose 2 ≤ colourBound V :=
  (Finset.le_sup (f := fun j => (Fintype.card (V j)).choose 2) (Finset.mem_univ i)).trans
    (le_max_right 3 _)

/-- The input family supplies both the threshold and the final graph order. -/
def computedOrder (F : ∀ i, KGraph 3 (V i)) (hF : ∀ i, (F i).edges.Nonempty)
    (q : ℕ) (hq : computedThreshold V ≤ q) : ℕ :=
  effectiveOrder F hF (computed_colour_size (V := V)) (by unfold colourBound; omega) hq

def computedGraph (F : ∀ i, KGraph 3 (V i)) (hF : ∀ i, (F i).edges.Nonempty)
    (q : ℕ) (hq : computedThreshold V ≤ q) : KGraph 3 (Fin (computedOrder F hF q hq)) :=
  effectiveGraph F hF (computed_colour_size (V := V)) (by unfold colourBound; omega) hq

theorem computedGraph_spec (F : ∀ i, KGraph 3 (V i)) (hF : ∀ i, (F i).edges.Nonempty)
    (q : ℕ) (hq : computedThreshold V ≤ q) :
    let H := computedGraph F hF q hq
    H.edges.Nonempty ∧
      VertexPairDensity.density (fun _ : Unit => H) = phi q 3 (VertexPairDensity.density F) ∧
      KGraph.rootFaceDichotomy F H q :=
  effectiveGraph_spec F hF (computed_colour_size (V := V)) (by unfold colourBound; omega) hq

end SingletonTransfer.VertexPairPaletteTransfer
