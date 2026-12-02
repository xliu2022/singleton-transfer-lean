module

public import SingletonTransfer.Palette.EncodedCatalogue
public import SingletonTransfer.Theorems.ProductObstruction
public import SingletonTransfer.Theorems.EffectiveFaceCompiler

/-!
# The actual finite graph for the uniform palette obstruction

The guarded product is encoded without losing any colours and passed to the
effective face compiler. The computed graph excludes every original root-class
palette in every vertex order, while every palette above the root-class
capacity colours it. These are finite structural statements; no uniform
density characterization is used here.
-/

@[expose] public section

namespace SingletonTransfer.UniformPaletteTransfer

open Palette

universe u v w

variable {k h q : ℕ} {ι : Type u} {V : ι → Type v}
  [Fintype ι] [Nonempty ι] [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

omit [Fintype ι] [∀ i, DecidableEq (V i)] in
theorem arity_le_face_bound (F : ∀ i, KGraph k (V i))
    (hF : ∀ i, (F i).edges.Nonempty)
    (hsize : ∀ i, (Fintype.card (V i)).choose (k - 1) ≤ h) : k ≤ h := by
  classical
  let j : FaceFamily.Index F := Classical.choice inferInstance
  obtain ⟨t, ht⟩ := FaceFamily.palette_tuples_nonempty F hF j
  calc
    k = Fintype.card (Fin k) := (Fintype.card_fin k).symm
    _ ≤ Fintype.card (FaceFamily.Color F j) :=
      Fintype.card_le_of_injective t (FaceFamily.palette_rainbow F j t ht)
    _ = (Fintype.card (V j.1)).choose (k - 1) := FaceFamily.card_color F j
    _ ≤ h := hsize j.1

/-- The complete guard product, given its computable canonical colour names. -/
def palette (F : ∀ i, KGraph k (V i)) (q h : ℕ) : FinitePalette k :=
  GuardedCatalogue.encodedProduct (FaceFamily.palette F) q h (q ^ 2)
    (MomentBounds.rationalThreshold k q) false

/-- Encoding the product preserves its exclusion of every root-class target. -/
theorem palette_not_hom_to_rootClass (F : ∀ i, KGraph k (V i))
    (hF : ∀ i, (F i).edges.Nonempty)
    (hsize : ∀ i, (Fintype.card (V i)).choose (k - 1) ≤ h)
    (hk : 3 ≤ k) (hq : SelectorParameters.Q k h ≤ q)
    (T : FinitePalette k) (hT : RootClass (FaceFamily.palette F) q T.palette) :
    ¬ Nonempty (Hom (palette F q h).palette T.palette) := by
  rintro ⟨f⟩
  apply GuardedCatalogue.product_not_hom_to_rootClass (FaceFamily.palette F) false
    (FaceFamily.palette_rainbow F)
    (fun j => (FaceFamily.card_color F j).trans_le (hsize j.1))
    hk (arity_le_face_bound F hF hsize) hq hT
  exact ⟨f.comp (GuardedCatalogue.toEncodedProduct (FaceFamily.palette F)
    q h (q ^ 2) (MomentBounds.rationalThreshold k q) false)⟩

omit [Nonempty ι] in
/-- Every palette above the original root capacity receives the encoded product. -/
theorem palette_hom_of_capacity_lt (F : ∀ i, KGraph k (V i))
    (hF : ∀ i, (F i).edges.Nonempty)
    (hsize : ∀ i, (Fintype.card (V i)).choose (k - 1) ≤ h)
    (hk : 3 ≤ k) (hq : SelectorParameters.Q k h ≤ q)
    {C : Type w} [Fintype C] (P : Palette k C)
    (hdense : rootClassCapacity (FaceFamily.palette F) q < lagrangian P) :
    Nonempty (Hom (palette F q h).palette P) := by
  obtain ⟨f⟩ := GuardedCatalogue.product_hom_of_capacity_lt
    (FaceFamily.palette F) false (FaceFamily.palette_tuples_nonempty F hF)
    hk hq (fun j => (FaceFamily.card_color F j).trans_le (hsize j.1))
    P (by intro hfalse; cases hfalse) (by simpa using hdense)
  exact ⟨f.comp (GuardedCatalogue.fromEncodedProduct (FaceFamily.palette F)
    q h (q ^ 2) (MomentBounds.rationalThreshold k q) false)⟩

/-- The first successful finite host size selected by the executable face compiler. -/
def order (F : ∀ i, KGraph k (V i)) (hF : ∀ i, (F i).edges.Nonempty)
    (hsize : ∀ i, (Fintype.card (V i)).choose (k - 1) ≤ h)
    (hk : 3 ≤ k) (hq : SelectorParameters.Q k h ≤ q) : ℕ :=
  FinitePalette.faceCompilerOrder F (palette F q h) (by omega) hF
    (palette_not_hom_to_rootClass F hF hsize hk hq)

/-- The actual computable graph obtained from the complete finite product. -/
def graph (F : ∀ i, KGraph k (V i)) (hF : ∀ i, (F i).edges.Nonempty)
    (hsize : ∀ i, (Fintype.card (V i)).choose (k - 1) ≤ h)
    (hk : 3 ≤ k) (hq : SelectorParameters.Q k h ≤ q) :
    KGraph k (Fin (order F hF hsize hk hq)) :=
  FinitePalette.faceCompiler F (palette F q h) (by omega) hF
    (palette_not_hom_to_rootClass F hF hsize hk hq)

/-- The compiler's actual colouring by the encoded product. -/
def graph_colouring (F : ∀ i, KGraph k (V i)) (hF : ∀ i, (F i).edges.Nonempty)
    (hsize : ∀ i, (Fintype.card (V i)).choose (k - 1) ≤ h)
    (hk : 3 ≤ k) (hq : SelectorParameters.Q k h ≤ q) :
    KGraph.FaceColouring (graph F hF hsize hk hq) (palette F q h).palette :=
  FinitePalette.faceCompiler_colouring F (palette F q h) (by omega) hF
    (palette_not_hom_to_rootClass F hF hsize hk hq)

theorem graph_edges_nonempty (F : ∀ i, KGraph k (V i))
    (hF : ∀ i, (F i).edges.Nonempty)
    (hsize : ∀ i, (Fintype.card (V i)).choose (k - 1) ≤ h)
    (hk : 3 ≤ k) (hq : SelectorParameters.Q k h ≤ q) :
    (graph F hF hsize hk hq).edges.Nonempty :=
  FinitePalette.faceCompiler_edges_nonempty F (palette F q h) (by omega) hF
    (palette_not_hom_to_rootClass F hF hsize hk hq)

/-- Every labelling of the full face set repeats a root or contains an
all-star copy of an original input graph, with all its vertices retained. -/
theorem graph_dichotomy (F : ∀ i, KGraph k (V i))
    (hF : ∀ i, (F i).edges.Nonempty)
    (hsize : ∀ i, (Fintype.card (V i)).choose (k - 1) ≤ h)
    (hk : 3 ≤ k) (hq : SelectorParameters.Q k h ≤ q) :
    KGraph.rootFaceDichotomy F (graph F hF hsize hk hq) q :=
  FinitePalette.faceCompiler_dichotomy F (palette F q h) (by omega) hF
    (palette_not_hom_to_rootClass F hF hsize hk hq)

/-- The same computed graph excludes every root-class target in every order. -/
theorem graph_not_faceColouring_any_order (F : ∀ i, KGraph k (V i))
    (hF : ∀ i, (F i).edges.Nonempty)
    (hsize : ∀ i, (Fintype.card (V i)).choose (k - 1) ≤ h)
    (hk : 3 ≤ k) (hq : SelectorParameters.Q k h ≤ q)
    {C : Type w} [Fintype C] [DecidableEq C] (P : Palette k C)
    (hP : RootClass (FaceFamily.palette F) q P) :
    ∀ o : LinearOrder (Fin (order F hF hsize hk hq)),
      letI : LinearOrder (Fin (order F hF hsize hk hq)) := o
      ¬ Nonempty (KGraph.FaceColouring (graph F hF hsize hk hq) P) :=
  FinitePalette.faceCompiler_not_faceColouring_any_order F (palette F q h)
    (by omega) hF (palette_not_hom_to_rootClass F hF hsize hk hq) P hP

/-- Every palette strictly above the original root capacity colours the
actual output in its constructed vertex order. -/
theorem graph_faceColouring_of_capacity_lt (F : ∀ i, KGraph k (V i))
    (hF : ∀ i, (F i).edges.Nonempty)
    (hsize : ∀ i, (Fintype.card (V i)).choose (k - 1) ≤ h)
    (hk : 3 ≤ k) (hq : SelectorParameters.Q k h ≤ q)
    {C : Type w} [Fintype C] (P : Palette k C)
    (hdense : rootClassCapacity (FaceFamily.palette F) q < lagrangian P) :
    Nonempty (KGraph.FaceColouring (graph F hF hsize hk hq) P) := by
  obtain ⟨f⟩ := palette_hom_of_capacity_lt F hF hsize hk hq P hdense
  exact ⟨(graph_colouring F hF hsize hk hq).postcomp f⟩

end SingletonTransfer.UniformPaletteTransfer
