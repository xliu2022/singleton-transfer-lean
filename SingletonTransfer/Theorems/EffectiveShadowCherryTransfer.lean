module

public import SingletonTransfer.Theorems.EffectiveCherryTransfer
public import SingletonTransfer.Palette.ShadowFaceFamily
public import SingletonTransfer.Constructions.SupportedJoinBlowup
public import SingletonTransfer.Density.DirectedBlowup

/-! Effective cherry transfer at the actual shadow-pair threshold.
Redundant palette colours are restored by a finite blowup before the
original full-vertex compiler is run. -/

@[expose] public section

namespace SingletonTransfer

namespace Palette

variable {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

def finiteBlowup (P : Palette k V) (L : ℕ) : Palette k (V × Fin L) where
  tuples := Finset.univ.filter fun t => Prod.fst ∘ t ∈ P.tuples

theorem finiteBlowup_eq (P : Palette k V) (L : ℕ) :
    P.finiteBlowup L = P.blowup L := by
  apply congrArg Palette.mk
  ext t
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

end Palette

namespace ShadowCherryTransfer

open Palette

universe u v
variable {ι : Type u} [Fintype ι] [Nonempty ι] [Encodable ι] {V : ι → Type v}
  [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] [∀ i, Encodable (V i)]

variable (F : ∀ i, KGraph 3 (V i)) (hF : ∀ i, (F i).edges.Nonempty)
  (q h : ℕ) (hh : 1 ≤ h) (hq : 2 ^ 100 * h ^ 8 ≤ q)
  (hsize : ∀ i, ((F i).edgeShadow 2).card ≤ h)

def sourcePalette : FinitePalette 3 :=
  encodedDirectedSingleton (ShadowFaceFamily.palette F)
    (ShadowFaceFamily.palette_rainbow F) (ShadowFaceFamily.palette_tuples_nonempty F hF)
    q h hh hq (fun j => by
      rw [ShadowFaceFamily.card_color F (by decide)]
      exact hsize j.1)

theorem sourcePalette_spec :
    let P := (sourcePalette F hF q h hh hq hsize).palette
    P.Rainbow ∧ P.tuples.Nonempty ∧
      DirectedDensity.density (fun _ : Unit => P) = psi q (CherryDensity.density F) ∧
      ¬ Nonempty (JoinPartition (ShadowFaceFamily.palette F) P (Fin q)) := by
  have hs := encodedDirectedSingleton_spec (ShadowFaceFamily.palette F)
    (ShadowFaceFamily.palette_rainbow F) (ShadowFaceFamily.palette_tuples_nonempty F hF)
    q h hh hq (fun j => by
      rw [ShadowFaceFamily.card_color F (by decide)]
      exact hsize j.1)
  refine ⟨hs.1, hs.2.1, ?_, hs.2.2.2⟩
  rw [CherryDensity.density_eq_directed_face_density F hF]
  exact hs.2.2.1.trans (congrArg (psi q) (ShadowFaceFamily.directed_density_eq F hF))

def effectivePalette : FinitePalette 3 :=
  let P := sourcePalette F hF q h hh hq hsize
  let L := (q + 1) * CherryTransfer.colourBound V
  ⟨Fintype.card (Fin P.order × Fin L),
    (P.palette.finiteBlowup L).image (MixedTree.encodedEquivFin (Fin P.order × Fin L))⟩

theorem effectivePalette_spec :
    let P := (effectivePalette F hF q h hh hq hsize).palette
    P.Rainbow ∧ P.tuples.Nonempty ∧
      DirectedDensity.density (fun _ : Unit => P) = psi q (CherryDensity.density F) ∧
      ¬ Nonempty (JoinPartition (FaceFamily.palette F) P (Fin q)) := by
  classical
  let P := sourcePalette F hF q h hh hq hsize
  have hs := sourcePalette_spec F hF q h hh hq hsize
  let M := CherryTransfer.colourBound V
  have hM : 0 < M := by dsimp [M, CherryTransfer.colourBound]; omega
  let L := (q + 1) * M
  have hL : 0 < L := Nat.mul_pos (by omega) hM
  let e := MixedTree.encodedEquivFin (Fin P.order × Fin L)
  have heq : (effectivePalette F hF q h hh hq hsize).palette =
      (P.palette.blowup L).image e := by
    simp only [effectivePalette, Palette.finiteBlowup_eq]
    rfl
  have hB : (P.palette.blowup L).tuples.Nonempty := by
    obtain ⟨t, ht⟩ := hs.2.1
    exact ⟨fun j => (t j, ⟨0, hL⟩), mem_blowup.mpr ht⟩
  have hout : ¬ Nonempty (JoinPartition (FaceFamily.palette F) (P.palette.blowup L) (Fin q)) := by
    apply outside_join_blowup_of_homs (FaceFamily.palette F) (ShadowFaceFamily.palette F)
      (ShadowFaceFamily.fromFull F (by decide) hF) P.palette q M hM ?_ hs.2.2.2
    intro j
    rw [FaceFamily.card_color]
    exact (Finset.le_sup (f := fun i => (Fintype.card (V i)).choose 2)
      (Finset.mem_univ j.1)).trans (le_max_right 3 _)
  rw [heq]
  refine ⟨(hs.1.blowup).image e.injective, hB.image _, ?_, ?_⟩
  · change DirectedDensity.density (fun _ : Unit => (P.palette.blowup L).image e) = _
    rw [DirectedDensity.density_image (fun _ : Unit => P.palette.blowup L)
      (fun _ => hB) (fun _ => e)]
    exact (DirectedDensity.density_blowup_eq (fun _ : Unit => P.palette)
      (fun _ => hs.2.1) (fun _ => hs.1) L hL).trans hs.2.2.1
  · rintro ⟨H⟩
    exact hout ⟨H.comap (imageEquivEmbedding (P.palette.blowup L) e)⟩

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
  refine ⟨hH, ?_, hlabels, hlabels.to_pairRootDichotomy⟩
  apply le_antisymm
  · exact (CherryDensity.density_le_of_faceColouring _ hH P.palette hP.2.1 hP.1
      (P.pairFaceCompiler_colouring F (by decide) hF hP.2.1 hP.2.2.2)).trans_eq hP.2.2.1
  · exact CherryDensity.psi_le_density_of_fullPairRootDichotomy F hF _ hH q hlabels

omit [Nonempty ι] [Encodable ι] [∀ i, Encodable (V i)] in
def shadowBound (F : ∀ i, KGraph 3 (V i)) : ℕ :=
  Finset.univ.sup fun i => ((F i).edgeShadow 2).card

omit [Encodable ι] [∀ i, Encodable (V i)] [∀ i, Fintype (V i)] in
theorem shadowBound_pos (hF : ∀ i, (F i).edges.Nonempty) : 0 < shadowBound F := by
  classical
  let i : ι := Classical.choice inferInstance
  obtain ⟨E, hE⟩ := hF i
  obtain ⟨s, hs⟩ := Finset.powersetCard_nonempty.mpr
    (show 2 ≤ E.card by rw [(F i).uniform E hE]; decide)
  have hc : 0 < ((F i).edgeShadow 2).card :=
    Finset.card_pos.mpr ⟨s, Finset.mem_biUnion.mpr ⟨E, hE, hs⟩⟩
  exact hc.trans_le (Finset.le_sup (f := fun i => ((F i).edgeShadow 2).card)
    (Finset.mem_univ i))

omit [Nonempty ι] [Encodable ι] [∀ i, Encodable (V i)] in
def computedThreshold (F : ∀ i, KGraph 3 (V i)) : ℕ := 2 ^ 100 * shadowBound F ^ 8

def computedOrder (F : ∀ i, KGraph 3 (V i)) (hF : ∀ i, (F i).edges.Nonempty)
    (q : ℕ) (hq : computedThreshold F ≤ q) : ℕ :=
  effectiveOrder F hF q (shadowBound F) (shadowBound_pos F hF) hq
    (fun i => Finset.le_sup (f := fun i => ((F i).edgeShadow 2).card) (Finset.mem_univ i))

def computedGraph (F : ∀ i, KGraph 3 (V i)) (hF : ∀ i, (F i).edges.Nonempty)
    (q : ℕ) (hq : computedThreshold F ≤ q) : KGraph 3 (Fin (computedOrder F hF q hq)) :=
  effectiveGraph F hF q (shadowBound F) (shadowBound_pos F hF) hq
    (fun i => Finset.le_sup (f := fun i => ((F i).edgeShadow 2).card) (Finset.mem_univ i))

theorem computedGraph_spec (F : ∀ i, KGraph 3 (V i)) (hF : ∀ i, (F i).edges.Nonempty)
    (q : ℕ) (hq : computedThreshold F ≤ q) :
    let H := computedGraph F hF q hq
    H.edges.Nonempty ∧
      CherryDensity.density (fun _ : Unit => H) = psi q (CherryDensity.density F) ∧
      KGraph.fullPairRootDichotomy F H q ∧ KGraph.pairRootDichotomy F H q :=
  effectiveGraph_spec F hF q (shadowBound F) (shadowBound_pos F hF) hq
    (fun i => Finset.le_sup (f := fun i => ((F i).edgeShadow 2).card) (Finset.mem_univ i))

omit [Encodable ι] [∀ i, Encodable (V i)] in
theorem exists_cherry_transfer (F : ∀ i, KGraph 3 (V i))
    (hF : ∀ i, (F i).edges.Nonempty) {q h : ℕ}
    (hh : 1 ≤ h) (hq : 2 ^ 100 * h ^ 8 ≤ q)
    (hsize : ∀ i, ((F i).edgeShadow 2).card ≤ h) :
    ∃ n : ℕ, ∃ H : KGraph 3 (Fin n), H.edges.Nonempty ∧
      CherryDensity.density (fun _ : Unit => H) = psi q (CherryDensity.density F) ∧
      KGraph.fullPairRootDichotomy F H q ∧ KGraph.pairRootDichotomy F H q := by
  classical
  let : Encodable ι := Encodable.ofEquiv _ (Fintype.equivFin ι)
  let (i : ι) : Encodable (V i) := Encodable.ofEquiv _ (Fintype.equivFin (V i))
  exact ⟨effectiveOrder F hF q h hh hq hsize,
    effectiveGraph F hF q h hh hq hsize, effectiveGraph_spec F hF q h hh hq hsize⟩

omit [Encodable ι] [∀ i, Encodable (V i)] in
theorem cherry_transfer (F : ∀ i, KGraph 3 (V i)) (hF : ∀ i, (F i).edges.Nonempty)
    (q : ℕ) (hq : computedThreshold F ≤ q) :
    ∃ n : ℕ, ∃ H : KGraph 3 (Fin n), H.edges.Nonempty ∧
      CherryDensity.density (fun _ : Unit => H) = psi q (CherryDensity.density F) ∧
      KGraph.fullPairRootDichotomy F H q ∧ KGraph.pairRootDichotomy F H q :=
  exists_cherry_transfer F hF (shadowBound_pos F hF) hq
    (fun i => Finset.le_sup (f := fun i => ((F i).edgeShadow 2).card) (Finset.mem_univ i))

end ShadowCherryTransfer

end SingletonTransfer
