module

public import SingletonTransfer.Theorems.DirectedSingleton
public import SingletonTransfer.Theorems.PairFaceCompiler
public import SingletonTransfer.Density.CherryCompilerBounds

/-! The complete original-host cherry transfer by an actual finite three-graph. -/

@[expose] public section

namespace SingletonTransfer.CherryTransfer

universe u v
variable {ι : Type u} [Fintype ι] [Nonempty ι] {V : ι → Type v}
  [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

theorem exists_cherry_transfer (F : ∀ i, KGraph 3 (V i))
    (hF : ∀ i, (F i).edges.Nonempty) {q h : ℕ}
    (hh : 1 ≤ h) (hq : 2^100*h^8 ≤ q)
    (hsize : ∀ i, (Fintype.card (V i)).choose 2 ≤ h) :
    ∃ n : ℕ, ∃ H : KGraph 3 (Fin n), H.edges.Nonempty ∧
      CherryDensity.density (fun _ : Unit => H) = psi q (CherryDensity.density F) ∧
      KGraph.fullPairRootDichotomy F H q ∧ KGraph.pairRootDichotomy F H q := by
  classical
  let Base := Palette.FaceFamily.palette F
  let instColor : ∀ j : Palette.FaceFamily.Index F, Nonempty (Palette.FaceFamily.Color F j) := by
    intro j
    obtain ⟨t,_⟩ := Palette.FaceFamily.palette_tuples_nonempty F hF j
    exact ⟨t 0⟩
  have hsize' (j : Palette.FaceFamily.Index F) :
      Fintype.card (Palette.FaceFamily.Color F j) ≤ h := by
    rw [Palette.FaceFamily.card_color]
    exact hsize j.1
  obtain ⟨n,P,hR,hT,hden,hout⟩ := Palette.exists_directed_singleton Base
    (Palette.FaceFamily.palette_rainbow F) (Palette.FaceFamily.palette_tuples_nonempty F hF)
    hh hq hsize'
  obtain ⟨m,H,hH,⟨f⟩,hlabels⟩ :=
    Palette.exists_pair_face_compiler F P (by norm_num) hF hT hout
  refine ⟨m,H,hH,?_,hlabels,hlabels.to_pairRootDichotomy⟩
  apply le_antisymm
  · have hu := CherryDensity.density_le_of_faceColouring H hH P hT hR f
    rw [hden] at hu
    rw [CherryDensity.density_eq_directed_face_density F hF]
    exact hu
  · exact CherryDensity.psi_le_density_of_fullPairRootDichotomy F hF H hH q hlabels

omit [Nonempty ι] [∀ i, DecidableEq (V i)] in
def colourBound (V : ι → Type v) [∀ i, Fintype (V i)] : ℕ :=
  max 3 (Finset.univ.sup fun i => (Fintype.card (V i)).choose 2)

omit [Nonempty ι] [∀ i, DecidableEq (V i)] in
def computedThreshold (V : ι → Type v) [∀ i, Fintype (V i)] : ℕ :=
  2^100*colourBound V^8

theorem cherry_transfer (F : ∀ i, KGraph 3 (V i))
    (hF : ∀ i, (F i).edges.Nonempty) (q : ℕ) (hq : computedThreshold V ≤ q) :
    ∃ n : ℕ, ∃ H : KGraph 3 (Fin n), H.edges.Nonempty ∧
      CherryDensity.density (fun _ : Unit => H) = psi q (CherryDensity.density F) ∧
      KGraph.fullPairRootDichotomy F H q ∧ KGraph.pairRootDichotomy F H q :=
  exists_cherry_transfer F hF (by unfold colourBound; omega) hq
    (fun i => (Finset.le_sup (f := fun i => (Fintype.card (V i)).choose 2)
      (Finset.mem_univ i)).trans (le_max_right 3 _))

end SingletonTransfer.CherryTransfer
