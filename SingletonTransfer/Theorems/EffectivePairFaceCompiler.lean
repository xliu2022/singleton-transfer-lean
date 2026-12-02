module

public import SingletonTransfer.Hypergraph.PairLabelDecision
public import SingletonTransfer.Theorems.PairFaceCompiler
public import Mathlib.Logic.Encodable.Pi

/-! Executable Ramsey realization for the literal independent-root join obstruction. -/

@[expose] public section

namespace SingletonTransfer.Palette

universe u v w
variable {k : ℕ} {ι : Type u} {A : ι → Type v} {C : Type w}
  [Fintype ι] [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
  [Fintype C] [DecidableEq C] [Encodable C]

def searchPairFaceRealizationColours (F : ∀ i, KGraph k (A i)) (P : Palette k C) (q : ℕ)
    (h : ∃ n, ∃ χ, pairFaceRealizationTest F P q n χ) :
    Face (k-1) (Fin (firstPairFaceRealizationSize F P q h)) → C := by
  let : LinearOrder (Face (k-1) (Fin (firstPairFaceRealizationSize F P q h)) → C) :=
    LinearOrder.lift' Encodable.encode Encodable.encode_injective
  exact (pairFaceRealizationCandidates F P q (firstPairFaceRealizationSize F P q h)).min'
    (firstPairFaceRealizationSize_spec F P q h)

theorem searchPairFaceRealizationColours_spec (F : ∀ i, KGraph k (A i)) (P : Palette k C) (q : ℕ)
    (h : ∃ n, ∃ χ, pairFaceRealizationTest F P q n χ) :
    pairFaceRealizationTest F P q (firstPairFaceRealizationSize F P q h)
      (searchPairFaceRealizationColours F P q h) := by
  let : LinearOrder (Face (k-1) (Fin (firstPairFaceRealizationSize F P q h)) → C) :=
    LinearOrder.lift' Encodable.encode Encodable.encode_injective
  exact (mem_pairFaceRealizationCandidates F P q _ _).mp
    (Finset.min'_mem _ (firstPairFaceRealizationSize_spec F P q h))

end SingletonTransfer.Palette

namespace SingletonTransfer.FinitePalette

universe u v
variable {k q : ℕ} {ι : Type u} {A : ι → Type v}
  [Fintype ι] [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]

variable (F : ∀ i, KGraph k (A i)) (P : FinitePalette k)
  (hk : 2 ≤ k) (hF : ∀ i, (F i).edges.Nonempty) (hT : P.palette.tuples.Nonempty)
  (hout : ¬ Nonempty (Palette.JoinPartition (Palette.FaceFamily.palette F) P.palette (Fin q)))

include hk hF hT hout

omit [∀ i, DecidableEq (A i)] in
theorem pairFaceCompiler_search_terminates :
    ∃ n, ∃ χ, Palette.pairFaceRealizationTest F P.palette q n χ :=
  Palette.exists_pair_face_realization F P.palette hk hF hT hout

def pairFaceCompilerOrder : ℕ :=
  Palette.firstPairFaceRealizationSize F P.palette q
    (pairFaceCompiler_search_terminates F P hk hF hT hout)

def pairFaceCompilerColours :
    Face (k-1) (Fin (pairFaceCompilerOrder F P hk hF hT hout)) → Fin P.order :=
  Palette.searchPairFaceRealizationColours F P.palette q
    (pairFaceCompiler_search_terminates F P hk hF hT hout)

def pairFaceCompiler : KGraph k (Fin (pairFaceCompilerOrder F P hk hF hT hout)) :=
  P.palette.graphOfFaceColours (pairFaceCompilerColours F P hk hF hT hout)

def pairFaceCompiler_colouring :
    KGraph.FaceColouring (pairFaceCompiler F P hk hF hT hout) P.palette :=
  P.palette.graphOfFaceColours_colouring (pairFaceCompilerColours F P hk hF hT hout)

theorem pairFaceCompiler_edges_nonempty :
    (pairFaceCompiler F P hk hF hT hout).edges.Nonempty :=
  (Palette.searchPairFaceRealizationColours_spec F P.palette q
    (pairFaceCompiler_search_terminates F P hk hF hT hout)).1

theorem pairFaceCompiler_dichotomy :
    KGraph.fullPairRootDichotomy F (pairFaceCompiler F P hk hF hT hout) q :=
  (Palette.searchPairFaceRealizationColours_spec F P.palette q
    (pairFaceCompiler_search_terminates F P hk hF hT hout)).2

theorem pairFaceCompiler_properties :
    (pairFaceCompiler F P hk hF hT hout).edges.Nonempty ∧
      Nonempty (KGraph.FaceColouring (pairFaceCompiler F P hk hF hT hout) P.palette) ∧
      KGraph.fullPairRootDichotomy F (pairFaceCompiler F P hk hF hT hout) q :=
  ⟨pairFaceCompiler_edges_nonempty F P hk hF hT hout,
    ⟨pairFaceCompiler_colouring F P hk hF hT hout⟩,pairFaceCompiler_dichotomy F P hk hF hT hout⟩

end SingletonTransfer.FinitePalette
