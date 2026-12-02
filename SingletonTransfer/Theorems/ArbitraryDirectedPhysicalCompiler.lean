module

public import SingletonTransfer.Theorems.EffectiveShadowCherryTransfer
public import SingletonTransfer.Hypergraph.PairRootClass

/-! Effective physical realization of every finite directed join obstruction
on actual shadow pairs. No large-q bound or singleton-construction premise
is imposed on the input relation. Isolated source vertices are retained. -/

@[expose] public section

namespace SingletonTransfer.Palette

universe u v w
variable {k : ℕ} {ι : Type u} {C : ι → Type v} {V : Type w}

theorem tuples_nonempty_of_outside_join (F : ∀ i, Palette k (C i))
    (hF : ∀ i, (F i).tuples.Nonempty) (P : Palette k V) (q : ℕ)
    (hout : ¬ Nonempty (JoinPartition F P (Fin q))) : P.tuples.Nonempty := by
  by_contra h
  apply hout
  refine ⟨⟨fun _ => none, ?_, ?_⟩⟩
  · intro _ t ht
    exact (h ⟨t,ht⟩).elim
  · intro i f
    obtain ⟨t,ht⟩ := hF i
    exact (h ⟨_,f.map_tuple t ht⟩).elim

end SingletonTransfer.Palette

namespace SingletonTransfer.DirectedPhysicalCompiler

open Palette

universe u v
variable {ι : Type u} [Fintype ι] {V : ι → Type v}
  [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

variable (F : ∀ i, KGraph 3 (V i)) (hF : ∀ i, (F i).edges.Nonempty)
  (R : FinitePalette 3) (q : ℕ)
  (hout : ¬ Nonempty (JoinPartition (ShadowFaceFamily.palette F) R.palette (Fin q)))

def liftMultiplicity : ℕ := (q+1) * CherryTransfer.colourBound V

def liftedPalette : Palette 3 (Fin R.order × Fin (liftMultiplicity (V := V) q)) :=
  R.palette.finiteBlowup (liftMultiplicity (V := V) q)

include hF hout in
omit [∀ i, DecidableEq (V i)] in
theorem liftedPalette_nonempty : (liftedPalette (V := V) R q).tuples.Nonempty := by
  obtain ⟨t,ht⟩ := tuples_nonempty_of_outside_join _
    (ShadowFaceFamily.palette_tuples_nonempty F hF) R.palette q hout
  have hL : 0 < liftMultiplicity (V := V) q := by
    dsimp [liftMultiplicity,CherryTransfer.colourBound]
    positivity
  exact ⟨fun j => (t j,⟨0,hL⟩), by
    simpa only [liftedPalette,Palette.finiteBlowup_eq,mem_blowup,Function.comp_def] using ht⟩

include hF hout in
omit [∀ i, DecidableEq (V i)] in
theorem liftedPalette_outside :
    ¬ Nonempty (JoinPartition (FaceFamily.palette F) (liftedPalette (V := V) R q) (Fin q)) := by
  rw [liftedPalette,Palette.finiteBlowup_eq]
  apply outside_join_blowup_of_homs (FaceFamily.palette F) (ShadowFaceFamily.palette F)
    (ShadowFaceFamily.fromFull F (by decide) hF) R.palette q (CherryTransfer.colourBound V)
    (by dsimp [CherryTransfer.colourBound]; omega) ?_ hout
  intro j
  rw [FaceFamily.card_color]
  exact (Finset.le_sup (f := fun i => (Fintype.card (V i)).choose 2)
    (Finset.mem_univ j.1)).trans (le_max_right 3 _)

include hF hout in
omit [∀ i, DecidableEq (V i)] in
theorem search_terminates :
    ∃ n, ∃ χ, pairFaceRealizationTest F (liftedPalette (V := V) R q) q n χ :=
  exists_pair_face_realization F _ (by decide) hF
    (liftedPalette_nonempty F hF R q hout) (liftedPalette_outside F hF R q hout)

def order : ℕ :=
  firstPairFaceRealizationSize F (liftedPalette (V := V) R q) q (search_terminates F hF R q hout)

def colours : Face 2 (Fin (order F hF R q hout)) →
    Fin R.order × Fin (liftMultiplicity (V := V) q) :=
  searchPairFaceRealizationColours F (liftedPalette (V := V) R q) q
    (search_terminates F hF R q hout)

def graph : KGraph 3 (Fin (order F hF R q hout)) :=
  (liftedPalette (V := V) R q).graphOfFaceColours (colours F hF R q hout)

def projection : Hom (liftedPalette (V := V) R q) R.palette where
  toFun := Prod.fst
  map_tuple := by
    intro t ht
    exact (Finset.mem_filter.mp ht).2

def colouring : KGraph.FaceColouring (graph F hF R q hout) R.palette :=
  ((liftedPalette (V := V) R q).graphOfFaceColours_colouring (colours F hF R q hout)).postcomp
    (projection (V := V) R q)

def shadowColouring : Hom (graph F hF R q hout).facePalette.finiteSupportPalette R.palette :=
  (colouring F hF R q hout).comp (graph F hF R q hout).facePalette.finiteSupportInclusion

theorem graph_spec (hR : R.palette.Rainbow) :
    let H := graph F hF R q hout
    H.edges.Nonempty ∧ ¬ KGraph.PairRootClass F H q ∧
      Nonempty (KGraph.FaceColouring H R.palette) ∧
      psi q (CherryDensity.density F) ≤ CherryDensity.density (fun _ : Unit => H) ∧
      CherryDensity.density (fun _ : Unit => H) ≤ DirectedDensity.density (fun _ : Unit => R.palette) := by
  have hs := searchPairFaceRealizationColours_spec F (liftedPalette (V := V) R q) q
    (search_terminates F hF R q hout)
  have hH : (graph F hF R q hout).edges.Nonempty := hs.1
  have hlabels : KGraph.fullPairRootDichotomy F (graph F hF R q hout) q := hs.2
  refine ⟨hH, (KGraph.pairRootDichotomy_iff_not_pairRootClass F _).mp
    hlabels.to_pairRootDichotomy, ⟨colouring F hF R q hout⟩, ?_, ?_⟩
  · exact CherryDensity.psi_le_density_of_fullPairRootDichotomy F hF _ hH q hlabels
  · exact CherryDensity.density_le_of_faceColouring _ hH R.palette
      (tuples_nonempty_of_outside_join _ (ShadowFaceFamily.palette_tuples_nonempty F hF)
        R.palette q hout) hR (colouring F hF R q hout)

theorem shadow_graph_spec (hR : R.palette.Rainbow) :
    let H := graph F hF R q hout
    H.edges.Nonempty ∧ ¬ KGraph.PairRootClass F H q ∧
      Nonempty (Hom H.facePalette.finiteSupportPalette R.palette) ∧
      psi q (CherryDensity.density F) ≤ CherryDensity.density (fun _ : Unit => H) ∧
      CherryDensity.density (fun _ : Unit => H) ≤ DirectedDensity.density (fun _ : Unit => R.palette) := by
  have hs := graph_spec F hF R q hout hR
  exact ⟨hs.1,hs.2.1,⟨shadowColouring F hF R q hout⟩,hs.2.2.2⟩

end SingletonTransfer.DirectedPhysicalCompiler
