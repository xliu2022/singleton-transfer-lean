module

public import SingletonTransfer.Hypergraph.FaceLabelDecision
public import SingletonTransfer.Theorems.FaceCompiler
public import Mathlib.Logic.Encodable.Pi

/-!
# An executable finite face compiler

The search first tests successive host sizes. At the first successful size,
it selects the least encoded member of the finite set of successful face
colourings. The proved face realization theorem supplies termination.

The public compiler accepts the existing finite palette encoding, whose
colours are `Fin P.order`. Its output, including its actual colouring, is an
ordinary computable definition. The graph includes all host vertices and the
obstruction applies to every order of that full vertex set.
-/

@[expose] public section

namespace SingletonTransfer.Palette

universe u v w

variable {k : ℕ} {ι : Type u} {A : ι → Type v} {C : Type w}
  [Fintype ι] [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
  [Fintype C] [DecidableEq C] [Encodable C]

/-- Select an actual successful colouring by a finite minimum in the order
induced by its explicit natural-number encoding. -/
def searchFaceRealizationColours (F : ∀ i, KGraph k (A i))
    (P : Palette k C) (q : ℕ)
    (h : ∃ n, ∃ χ, faceRealizationTest F P q n χ) :
    Face (k - 1) (Fin (firstFaceRealizationSize F P q h)) → C := by
  let : LinearOrder
      (Face (k - 1) (Fin (firstFaceRealizationSize F P q h)) → C) :=
    LinearOrder.lift' Encodable.encode Encodable.encode_injective
  exact (faceRealizationCandidates F P q (firstFaceRealizationSize F P q h)).min'
    (firstFaceRealizationSize_spec F P q h)

theorem searchFaceRealizationColours_spec (F : ∀ i, KGraph k (A i))
    (P : Palette k C) (q : ℕ)
    (h : ∃ n, ∃ χ, faceRealizationTest F P q n χ) :
    faceRealizationTest F P q (firstFaceRealizationSize F P q h)
      (searchFaceRealizationColours F P q h) := by
  let : LinearOrder
      (Face (k - 1) (Fin (firstFaceRealizationSize F P q h)) → C) :=
    LinearOrder.lift' Encodable.encode Encodable.encode_injective
  exact (mem_faceRealizationCandidates F P q _ _).mp
    (Finset.min'_mem _ (firstFaceRealizationSize_spec F P q h))

end SingletonTransfer.Palette

namespace SingletonTransfer.FinitePalette

universe u v w

variable {k q : ℕ} {ι : Type u} {A : ι → Type v}
  [Fintype ι] [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]

variable (F : ∀ i, KGraph k (A i)) (P : FinitePalette k)
  (hk : 2 ≤ k) (hF : ∀ i, (F i).edges.Nonempty)
  (hP : ∀ T : FinitePalette k,
    Palette.RootClass (Palette.FaceFamily.palette F) q T.palette →
      ¬ Nonempty (Palette.Hom P.palette T.palette))

include hk hF hP

omit [∀ i, DecidableEq (A i)] in
/-- The finite Ramsey realization proof establishes termination of the
fully decidable search. This is a theorem, not an additional search input. -/
theorem faceCompiler_search_terminates :
    ∃ n, ∃ χ, Palette.faceRealizationTest F P.palette q n χ :=
  Palette.exists_face_realization F P.palette hk hF hP

/-- The least host size passing the finite face-label test. -/
def faceCompilerOrder : ℕ :=
  Palette.firstFaceRealizationSize F P.palette q
    (faceCompiler_search_terminates F P hk hF hP)

/-- The concrete face colouring selected at the first successful host size. -/
def faceCompilerColours :
    Face (k - 1) (Fin (faceCompilerOrder F P hk hF hP)) → Fin P.order :=
  Palette.searchFaceRealizationColours F P.palette q
    (faceCompiler_search_terminates F P hk hF hP)

/-- The actual finite hypergraph produced by the effective compiler. -/
def faceCompiler : KGraph k (Fin (faceCompilerOrder F P hk hF hP)) :=
  P.palette.graphOfFaceColours (faceCompilerColours F P hk hF hP)

/-- The output comes with its actual colouring by the input palette. -/
def faceCompiler_colouring :
    KGraph.FaceColouring (faceCompiler F P hk hF hP) P.palette :=
  P.palette.graphOfFaceColours_colouring (faceCompilerColours F P hk hF hP)

@[simp] theorem faceCompiler_colouring_apply
    (s : Face (k - 1) (Fin (faceCompilerOrder F P hk hF hP))) :
    faceCompiler_colouring F P hk hF hP s = faceCompilerColours F P hk hF hP s := rfl

theorem faceCompiler_edges_nonempty :
    (faceCompiler F P hk hF hP).edges.Nonempty :=
  (Palette.searchFaceRealizationColours_spec F P.palette q
    (faceCompiler_search_terminates F P hk hF hP)).1

theorem faceCompiler_dichotomy :
    KGraph.rootFaceDichotomy F (faceCompiler F P hk hF hP) q :=
  (Palette.searchFaceRealizationColours_spec F P.palette q
    (faceCompiler_search_terminates F P hk hF hP)).2

/-- No larger host is selected when a successful candidate is already given. -/
theorem faceCompilerOrder_le (n : ℕ) (χ : Face (k - 1) (Fin n) → Fin P.order)
    (hχ : Palette.faceRealizationTest F P.palette q n χ) :
    faceCompilerOrder F P hk hF hP ≤ n :=
  Palette.firstFaceRealizationSize_min F P.palette q
    (faceCompiler_search_terminates F P hk hF hP) n χ hχ

/-- The computed graph excludes every finite root-class palette, in every
order on all its vertices. The target colour type need not be a `Fin` type. -/
theorem faceCompiler_not_faceColouring_any_order
    {D : Type w} [Fintype D] [DecidableEq D] (T : Palette k D)
    (hT : Palette.RootClass (Palette.FaceFamily.palette F) q T) :
    ∀ o : LinearOrder (Fin (faceCompilerOrder F P hk hF hP)),
      letI : LinearOrder (Fin (faceCompilerOrder F P hk hF hP)) := o
      ¬ Nonempty (KGraph.FaceColouring (faceCompiler F P hk hF hP) T) :=
  KGraph.not_faceColouring_any_order_of_rootFace_dichotomy
    F (faceCompiler F P hk hF hP) (by omega) hF
    (faceCompiler_dichotomy F P hk hF hP) hT

/-- The complete effective realization statement for the actual computed
output; no existence or Ramsey premise remains in this interface. -/
theorem faceCompiler_properties :
    (faceCompiler F P hk hF hP).edges.Nonempty ∧
    Nonempty (KGraph.FaceColouring (faceCompiler F P hk hF hP) P.palette) ∧
    KGraph.rootFaceDichotomy F (faceCompiler F P hk hF hP) q ∧
    ∀ T : FinitePalette k,
      Palette.RootClass (Palette.FaceFamily.palette F) q T.palette →
        ∀ o : LinearOrder (Fin (faceCompilerOrder F P hk hF hP)),
          letI : LinearOrder (Fin (faceCompilerOrder F P hk hF hP)) := o
          ¬ Nonempty (KGraph.FaceColouring (faceCompiler F P hk hF hP) T.palette) := by
  refine ⟨faceCompiler_edges_nonempty F P hk hF hP,
    ⟨faceCompiler_colouring F P hk hF hP⟩, faceCompiler_dichotomy F P hk hF hP, ?_⟩
  intro T hT
  exact faceCompiler_not_faceColouring_any_order F P hk hF hP T.palette hT

end SingletonTransfer.FinitePalette
