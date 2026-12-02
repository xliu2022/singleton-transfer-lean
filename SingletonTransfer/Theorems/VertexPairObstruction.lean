module

public import SingletonTransfer.Palette.VertexPairCatalogue
public import SingletonTransfer.Theorems.EffectiveFaceCompiler

/-!
# Actual finite vertex-pair obstruction graphs

For every supplied integer catalogue cutoff, the product and its compiled
graph are executable definitions. The graph excludes the complete literal
root class in every vertex order and carries the actual root-face dichotomy.
The next module chooses a sufficient cutoff by the proved degree guard.
-/

@[expose] public section

namespace SingletonTransfer.VertexPairPaletteTransfer

open Palette

universe u v w
variable {h q : ℕ} {ι : Type u} {V : ι → Type v}
  [Fintype ι] [Nonempty ι] [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

def palette (F : ∀ i, KGraph 3 (V i)) (q b : ℕ) : FinitePalette 3 :=
  VertexPairCatalogue.encodedProduct (FaceFamily.palette F) q b

theorem palette_not_hom_to_rootClass (F : ∀ i, KGraph 3 (V i))
    (hsize : ∀ i, (Fintype.card (V i)).choose 2 ≤ h)
    (hh : 1 ≤ h) (hq : 2 ^ 100 * h ^ 8 ≤ q) (b : ℕ)
    (T : FinitePalette 3) (hT : RootClass (FaceFamily.palette F) q T.palette) :
    ¬ Nonempty (Hom (palette F q b).palette T.palette) :=
  VertexPairCatalogue.encodedProduct_not_hom_to_rootClass hh hq
    (FaceFamily.palette_rainbow F)
    (fun j => (FaceFamily.card_color F j).trans_le (hsize j.1)) T.palette hT

def order (F : ∀ i, KGraph 3 (V i)) (hF : ∀ i, (F i).edges.Nonempty)
    (hsize : ∀ i, (Fintype.card (V i)).choose 2 ≤ h)
    (hh : 1 ≤ h) (hq : 2 ^ 100 * h ^ 8 ≤ q) (b : ℕ) : ℕ :=
  FinitePalette.faceCompilerOrder F (palette F q b) (by decide) hF
    (palette_not_hom_to_rootClass F hsize hh hq b)

def graph (F : ∀ i, KGraph 3 (V i)) (hF : ∀ i, (F i).edges.Nonempty)
    (hsize : ∀ i, (Fintype.card (V i)).choose 2 ≤ h)
    (hh : 1 ≤ h) (hq : 2 ^ 100 * h ^ 8 ≤ q) (b : ℕ) :
    KGraph 3 (Fin (order F hF hsize hh hq b)) :=
  FinitePalette.faceCompiler F (palette F q b) (by decide) hF
    (palette_not_hom_to_rootClass F hsize hh hq b)

def graph_colouring (F : ∀ i, KGraph 3 (V i)) (hF : ∀ i, (F i).edges.Nonempty)
    (hsize : ∀ i, (Fintype.card (V i)).choose 2 ≤ h)
    (hh : 1 ≤ h) (hq : 2 ^ 100 * h ^ 8 ≤ q) (b : ℕ) :
    KGraph.FaceColouring (graph F hF hsize hh hq b) (palette F q b).palette :=
  FinitePalette.faceCompiler_colouring F (palette F q b) (by decide) hF
    (palette_not_hom_to_rootClass F hsize hh hq b)

theorem graph_edges_nonempty (F : ∀ i, KGraph 3 (V i)) (hF : ∀ i, (F i).edges.Nonempty)
    (hsize : ∀ i, (Fintype.card (V i)).choose 2 ≤ h)
    (hh : 1 ≤ h) (hq : 2 ^ 100 * h ^ 8 ≤ q) (b : ℕ) :
    (graph F hF hsize hh hq b).edges.Nonempty :=
  FinitePalette.faceCompiler_edges_nonempty F (palette F q b) (by decide) hF
    (palette_not_hom_to_rootClass F hsize hh hq b)

theorem graph_dichotomy (F : ∀ i, KGraph 3 (V i)) (hF : ∀ i, (F i).edges.Nonempty)
    (hsize : ∀ i, (Fintype.card (V i)).choose 2 ≤ h)
    (hh : 1 ≤ h) (hq : 2 ^ 100 * h ^ 8 ≤ q) (b : ℕ) :
    KGraph.rootFaceDichotomy F (graph F hF hsize hh hq b) q :=
  FinitePalette.faceCompiler_dichotomy F (palette F q b) (by decide) hF
    (palette_not_hom_to_rootClass F hsize hh hq b)

theorem graph_not_faceColouring_any_order
    (F : ∀ i, KGraph 3 (V i)) (hF : ∀ i, (F i).edges.Nonempty)
    (hsize : ∀ i, (Fintype.card (V i)).choose 2 ≤ h)
    (hh : 1 ≤ h) (hq : 2 ^ 100 * h ^ 8 ≤ q) (b : ℕ)
    {C : Type w} [Fintype C] [DecidableEq C] (P : Palette 3 C)
    (hP : RootClass (FaceFamily.palette F) q P) :
    ∀ o : LinearOrder (Fin (order F hF hsize hh hq b)),
      letI : LinearOrder (Fin (order F hF hsize hh hq b)) := o
      ¬ Nonempty (KGraph.FaceColouring (graph F hF hsize hh hq b) P) :=
  FinitePalette.faceCompiler_not_faceColouring_any_order F (palette F q b)
    (by decide) hF (palette_not_hom_to_rootClass F hsize hh hq b) P hP

theorem graph_deficient_of_rootClass
    (F : ∀ i, KGraph 3 (V i)) (hF : ∀ i, (F i).edges.Nonempty)
    (hsize : ∀ i, (Fintype.card (V i)).choose 2 ≤ h)
    (hh : 1 ≤ h) (hq : 2 ^ 100 * h ^ 8 ≤ q) (b : ℕ)
    {C : Type w} [Fintype C] [DecidableEq C] (P : Palette 3 C)
    (hP : RootClass (FaceFamily.palette F) q P) :
    Deficient (FaceFamily.palette (fun _ : Unit => graph F hF hsize hh hq b)) P := by
  apply (FaceFamily.deficient_iff_no_colouring_any_order _ P).mpr
  intro _ o
  exact graph_not_faceColouring_any_order F hF hsize hh hq b P hP o

end SingletonTransfer.VertexPairPaletteTransfer
