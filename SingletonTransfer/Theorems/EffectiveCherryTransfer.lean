module

public import SingletonTransfer.Theorems.EncodedDirectedSingleton
public import SingletonTransfer.Palette.EncodedFaceFamily
public import SingletonTransfer.Theorems.EffectivePairFaceCompiler
public import SingletonTransfer.Theorems.CherryTransfer

/-! The complete executable cherry transfer on finitely encoded hypergraph families. -/

@[expose] public section

namespace SingletonTransfer.CherryTransfer

universe u v
variable {ι : Type u} [Fintype ι] [Nonempty ι] [Encodable ι] {V : ι → Type v}
  [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] [∀ i, Encodable (V i)]

variable (F : ∀ i, KGraph 3 (V i)) (hF : ∀ i, (F i).edges.Nonempty)
  (q h : ℕ) (hh : 1 ≤ h) (hq : 2^100*h^8 ≤ q)
  (hsize : ∀ i, (Fintype.card (V i)).choose 2 ≤ h)

def effectivePalette : FinitePalette 3 :=
  Palette.encodedDirectedSingleton (Palette.FaceFamily.palette F)
    (Palette.FaceFamily.palette_rainbow F) (Palette.FaceFamily.palette_tuples_nonempty F hF)
    q h hh hq (fun j => by rw [Palette.FaceFamily.card_color]; exact hsize j.1)

theorem effectivePalette_spec :
    let P := (effectivePalette F hF q h hh hq hsize).palette
    P.Rainbow ∧ P.tuples.Nonempty ∧
      DirectedDensity.density (fun _ : Unit => P) = psi q (CherryDensity.density F) ∧
      ¬ Nonempty (Palette.JoinPartition (Palette.FaceFamily.palette F) P (Fin q)) := by
  have hs := Palette.encodedDirectedSingleton_spec (Palette.FaceFamily.palette F)
    (Palette.FaceFamily.palette_rainbow F) (Palette.FaceFamily.palette_tuples_nonempty F hF)
    q h hh hq (fun j => by rw [Palette.FaceFamily.card_color]; exact hsize j.1)
  refine ⟨hs.1,hs.2.1,?_,hs.2.2.2⟩
  rw [CherryDensity.density_eq_directed_face_density F hF]
  exact hs.2.2.1

def effectiveOrder : ℕ :=
  (effectivePalette F hF q h hh hq hsize).pairFaceCompilerOrder F (by decide) hF
    (effectivePalette_spec F hF q h hh hq hsize).2.1
    (effectivePalette_spec F hF q h hh hq hsize).2.2.2

def effectiveGraph : KGraph 3 (Fin (effectiveOrder F hF q h hh hq hsize)) :=
  (effectivePalette F hF q h hh hq hsize).pairFaceCompiler F (by decide) hF
    (effectivePalette_spec F hF q h hh hq hsize).2.1
    (effectivePalette_spec F hF q h hh hq hsize).2.2.2

theorem effectiveGraph_spec :
    let H := effectiveGraph F hF q h hh hq hsize
    H.edges.Nonempty ∧
      CherryDensity.density (fun _ : Unit => H) = psi q (CherryDensity.density F) ∧
      KGraph.fullPairRootDichotomy F H q ∧ KGraph.pairRootDichotomy F H q := by
  let P := effectivePalette F hF q h hh hq hsize
  have hP := effectivePalette_spec F hF q h hh hq hsize
  have hH := P.pairFaceCompiler_edges_nonempty F (by decide) hF hP.2.1 hP.2.2.2
  have hlabels := P.pairFaceCompiler_dichotomy F (by decide) hF hP.2.1 hP.2.2.2
  refine ⟨hH,?_,hlabels,hlabels.to_pairRootDichotomy⟩
  apply le_antisymm
  · exact (CherryDensity.density_le_of_faceColouring _ hH P.palette hP.2.1 hP.1
      (P.pairFaceCompiler_colouring F (by decide) hF hP.2.1 hP.2.2.2)).trans_eq hP.2.2.1
  · exact CherryDensity.psi_le_density_of_fullPairRootDichotomy F hF _ hH q hlabels

end SingletonTransfer.CherryTransfer
