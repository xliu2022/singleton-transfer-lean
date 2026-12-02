module

public import SingletonTransfer.Theorems.ArbitraryDirectedPhysicalCompiler
public import SingletonTransfer.Palette.ManuscriptIncidenceFamily
public import SingletonTransfer.Hypergraph.PairRootWeakTransport
public import SingletonTransfer.Density.TestFamilyTransport

/-! Physical realization with the literal manuscript incidence order.
The returned graph is effectively relabelled in reverse vertex order;
its actual (ij,ik,jk) shadow relation maps to the given directed relation. -/

@[expose] public section

namespace SingletonTransfer.CherryDensity

universe u v
variable {ι : Type u} [Fintype ι] {V : ι → Type v}
  [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

theorem density_eq_directed_manuscript_incidence (F : ∀ i, KGraph 3 (V i))
    (hF : ∀ i, (F i).edges.Nonempty) :
    density F = DirectedDensity.density (Palette.ManuscriptIncidence.family F) := by
  rw [Palette.ManuscriptIncidence.density_eq F hF,Palette.ShadowFaceFamily.directed_density_eq F hF]
  exact density_eq_directed_face_density F hF

theorem density_le_of_manuscript_shadow_colouring {n : ℕ} (H : KGraph 3 (Fin n))
    (hH : H.edges.Nonempty) {C : Type*} [Fintype C] [DecidableEq C]
    (P : Palette 3 C) (hR : P.Rainbow)
    (f : Palette.Hom H.manuscriptShadowPalette P) :
    density (fun _ : Unit => H) ≤ DirectedDensity.density (fun _ : Unit => P) := by
  let G := H.relabel Fin.revPerm
  have hG : G.edges.Nonempty := hH.image _
  have fs : Palette.Hom G.facePalette.finiteSupportPalette P :=
    f.comp H.reversedShadowToManuscript.toHom
  have fc : KGraph.FaceColouring G P :=
    fs.comp (G.facePalette.toFiniteSupport (by decide)
      (by obtain ⟨e,he⟩ := hG; exact ⟨KGraph.faceTuple e (G.uniform e he),
        KGraph.faceTuple_mem_facePalette G e he⟩))
  have hP : P.tuples.Nonempty := by
    obtain ⟨t,ht⟩ := KGraph.facePalette_tuples_nonempty hG
    exact ⟨fc ∘ t,fc.map_tuple t ht⟩
  have hd := density_le_of_faceColouring G hG P hP hR fc
  have he := TestDensity.density_relabel_source_eq (fun _ : Unit => H)
    (fun _ => Fin.revPerm) tests
  exact he.symm.le.trans hd

end SingletonTransfer.CherryDensity

namespace SingletonTransfer.KGraph

def manuscriptReverseToShadow {k n : ℕ} (G : KGraph k (Fin n)) :
    Palette.Embedding (G.relabel Fin.revPerm).manuscriptShadowPalette
      G.facePalette.finiteSupportPalette := by
  have f := (G.relabel Fin.revPerm).manuscriptToReversedShadow
  rw [relabel_reverse_reverse] at f
  exact f

end SingletonTransfer.KGraph

namespace SingletonTransfer.ManuscriptDirectedCompiler

open Palette

universe u v
variable {ι : Type u} [Fintype ι] {V : ι → Type v}
  [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

variable (F : ∀ i, KGraph 3 (V i)) (hF : ∀ i, (F i).edges.Nonempty)
  (R : FinitePalette 3) (q : ℕ)
  (hout : ¬ Nonempty (JoinPartition (ManuscriptIncidence.family F) R.palette (Fin q)))

omit [Fintype ι] [∀ i, DecidableEq (V i)] in
include hout in
theorem outside_shadow :
    ¬ Nonempty (JoinPartition (ShadowFaceFamily.palette F) R.palette (Fin q)) :=
  fun h => hout ((ManuscriptIncidence.join_iff F R.palette q).mpr h)

def order : ℕ := DirectedPhysicalCompiler.order F hF R q (outside_shadow F R q hout)

def graph : KGraph 3 (Fin (order F hF R q hout)) :=
  (DirectedPhysicalCompiler.graph F hF R q (outside_shadow F R q hout)).relabel Fin.revPerm

def colouring : Hom (graph F hF R q hout).manuscriptShadowPalette R.palette := by
  exact (DirectedPhysicalCompiler.shadowColouring F hF R q (outside_shadow F R q hout)).comp
    (DirectedPhysicalCompiler.graph F hF R q (outside_shadow F R q hout)).manuscriptReverseToShadow.toHom

theorem graph_spec (hR : R.palette.Rainbow) :
    let H := graph F hF R q hout
    H.edges.Nonempty ∧ ¬ KGraph.PairRootClass F H q ∧
      Nonempty (Hom H.manuscriptShadowPalette R.palette) ∧
      psi q (CherryDensity.density F) ≤ CherryDensity.density (fun _ : Unit => H) ∧
      CherryDensity.density (fun _ : Unit => H) ≤ DirectedDensity.density (fun _ : Unit => R.palette) := by
  let G := DirectedPhysicalCompiler.graph F hF R q (outside_shadow F R q hout)
  have hs := DirectedPhysicalCompiler.graph_spec F hF R q (outside_shadow F R q hout) hR
  have hlabels : KGraph.pairRootDichotomy F G q :=
    (KGraph.pairRootDichotomy_iff_not_pairRootClass F G).mpr hs.2.1
  have hd : CherryDensity.density (fun _ : Unit => G.relabel Fin.revPerm) =
      CherryDensity.density (fun _ : Unit => G) :=
    TestDensity.density_relabel_source_eq (fun _ : Unit => G) (fun _ => Fin.revPerm) _
  refine ⟨?_, (KGraph.pairRootDichotomy_iff_not_pairRootClass F _).mp
    (hlabels.relabel Fin.revPerm), ⟨colouring F hF R q hout⟩, ?_, ?_⟩
  · simpa only [graph,KGraph.relabel,Finset.image_nonempty] using hs.1
  · exact hs.2.2.2.1.trans_eq hd.symm
  · exact hd.le.trans hs.2.2.2.2

end SingletonTransfer.ManuscriptDirectedCompiler
