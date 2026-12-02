module

public import SingletonTransfer.Hypergraph.ReverseFaceOrder
public import SingletonTransfer.Palette.PositionPermutationCounts
public import SingletonTransfer.Density.DirectedFamilyTransport
public import SingletonTransfer.Constructions.DirectedJoinPartition

/-! The actual shadow-incidence family in the manuscript coordinate order.
Reversal permutes the indexed vertex orders and gives literal injective
palette maps in both directions, so both density and join classes agree. -/

@[expose] public section

namespace SingletonTransfer

namespace KGraph

def manuscriptFacePalette {k n : ℕ} (F : KGraph k (Fin n)) :
    Palette k (Face (k-1) (Fin n)) where
  tuples := F.facePalette.tuples.image (fun t => t ∘ Fin.rev)

theorem manuscriptFacePalette_eq {k n : ℕ} (F : KGraph k (Fin n)) :
    F.manuscriptFacePalette = F.facePalette.permutePositions Fin.revPerm := rfl

def manuscriptShadowPalette {k n : ℕ} (F : KGraph k (Fin n)) :=
  F.manuscriptFacePalette.finiteSupportPalette

theorem card_manuscriptFacePalette_support {k n : ℕ} (F : KGraph k (Fin n))
    (hk : 0 < k) :
    F.manuscriptFacePalette.finiteTupleSupport.card = (F.edgeShadow (k-1)).card := by
  rw [manuscriptFacePalette_eq,Palette.finiteTupleSupport_permutePositions,
    card_facePalette_support F hk]

def manuscriptToReversedShadow {k n : ℕ} (F : KGraph k (Fin n)) :
    Palette.Embedding F.manuscriptShadowPalette (F.relabel Fin.revPerm).facePalette.finiteSupportPalette :=
  F.reverseFaceEmbedding.finiteSupport

def reversedShadowToManuscript {k n : ℕ} (F : KGraph k (Fin n)) :
    Palette.Embedding (F.relabel Fin.revPerm).facePalette.finiteSupportPalette F.manuscriptShadowPalette :=
  F.reverseFaceInverseEmbedding.finiteSupport

end KGraph

namespace Palette.ManuscriptIncidence

universe u v w
variable {ι : Type u} {C : ι → Type v} [∀ i, Fintype (C i)]
  [∀ i, DecidableEq (C i)] {k : ℕ}

def reverseIndex (F : ∀ i, KGraph k (C i)) (j : FaceFamily.Index F) : FaceFamily.Index F :=
  ⟨j.1,j.2.trans Fin.revPerm⟩

omit [∀ i, DecidableEq (C i)] in
theorem reverseIndex_reverseIndex (F : ∀ i, KGraph k (C i)) (j : FaceFamily.Index F) :
    reverseIndex F (reverseIndex F j) = j := by
  rcases j with ⟨i,e⟩
  change (⟨i,(e.trans Fin.revPerm).trans Fin.revPerm⟩ : FaceFamily.Index F) = ⟨i,e⟩
  apply congrArg (fun f : C i ≃ Fin (Fintype.card (C i)) => (⟨i,f⟩ : FaceFamily.Index F))
  ext x
  simp

def family (F : ∀ i, KGraph k (C i)) (j : FaceFamily.Index F) :=
  ((F j.1).relabel j.2).manuscriptShadowPalette

omit [∀ i, DecidableEq (C i)] in
theorem family_rainbow (F : ∀ i, KGraph k (C i)) (j : FaceFamily.Index F) :
    (family F j).Rainbow :=
  ((FaceFamily.palette_rainbow F j).permutePositions Fin.revPerm).finiteSupportPalette

theorem card_color (F : ∀ i, KGraph k (C i)) (hk : 0 < k) (j : FaceFamily.Index F) :
    Fintype.card (((F j.1).relabel j.2).manuscriptFacePalette.finiteTupleSupport) =
      ((F j.1).edgeShadow (k-1)).card := by
  rw [Fintype.card_coe,KGraph.card_manuscriptFacePalette_support _ hk,
    KGraph.card_edgeShadow_relabel]

def toReversedShadow (F : ∀ i, KGraph k (C i)) (j : FaceFamily.Index F) :
    Embedding (family F j) (ShadowFaceFamily.palette F (reverseIndex F j)) := by
  change Embedding ((F j.1).relabel j.2).manuscriptShadowPalette
    ((F j.1).relabel (j.2.trans Fin.revPerm)).facePalette.finiteSupportPalette
  rw [← KGraph.relabel_trans (F j.1) j.2 Fin.revPerm]
  exact ((F j.1).relabel j.2).manuscriptToReversedShadow

def fromReversedShadow (F : ∀ i, KGraph k (C i)) (j : FaceFamily.Index F) :
    Embedding (ShadowFaceFamily.palette F (reverseIndex F j)) (family F j) := by
  change Embedding ((F j.1).relabel (j.2.trans Fin.revPerm)).facePalette.finiteSupportPalette
    ((F j.1).relabel j.2).manuscriptShadowPalette
  rw [← KGraph.relabel_trans (F j.1) j.2 Fin.revPerm]
  exact ((F j.1).relabel j.2).reversedShadowToManuscript

def toShadow (F : ∀ i, KGraph k (C i)) (j : FaceFamily.Index F) :
    Embedding (family F (reverseIndex F j)) (ShadowFaceFamily.palette F j) := by
  have f := toReversedShadow F (reverseIndex F j)
  rw [reverseIndex_reverseIndex] at f
  exact f

def fromShadow (F : ∀ i, KGraph k (C i)) (j : FaceFamily.Index F) :
    Embedding (ShadowFaceFamily.palette F j) (family F (reverseIndex F j)) := by
  have f := fromReversedShadow F (reverseIndex F j)
  rw [reverseIndex_reverseIndex] at f
  exact f

omit [∀ i, DecidableEq (C i)] in
theorem family_nonempty (F : ∀ i, KGraph k (C i)) (hF : ∀ i, (F i).edges.Nonempty)
    (j : FaceFamily.Index F) : (family F j).tuples.Nonempty := by
  apply finiteSupportPalette_tuples_nonempty
  exact (FaceFamily.palette_tuples_nonempty F hF j).image _

omit [∀ i, DecidableEq (C i)] in
theorem density_eq [Fintype ι] (F : ∀ i, KGraph 3 (C i))
    (hF : ∀ i, (F i).edges.Nonempty) :
    DirectedDensity.density (family F) = DirectedDensity.density (ShadowFaceFamily.palette F) := by
  classical
  apply le_antisymm
  · exact DirectedDensity.density_le_of_embeddings _ _ (family_nonempty F hF)
      (fun j => ⟨reverseIndex F j,⟨toShadow F j⟩⟩)
  · exact DirectedDensity.density_le_of_embeddings _ _ (ShadowFaceFamily.palette_tuples_nonempty F hF)
      (fun j => ⟨reverseIndex F j,⟨fromReversedShadow F j⟩⟩)

omit [∀ i, DecidableEq (C i)] in
theorem join_iff (F : ∀ i, KGraph k (C i)) {V : Type w} (P : Palette k V) (q : ℕ) :
    Nonempty (JoinPartition (family F) P (Fin q)) ↔
      Nonempty (JoinPartition (ShadowFaceFamily.palette F) P (Fin q)) := by
  classical
  constructor
  · rintro ⟨H⟩
    refine ⟨⟨H.color,H.independent,?_⟩⟩
    intro j f
    obtain ⟨x,hx⟩ := H.data_free (reverseIndex F j) (f.comp (toShadow F j))
    exact ⟨toShadow F j x,hx⟩
  · rintro ⟨H⟩
    refine ⟨⟨H.color,H.independent,?_⟩⟩
    intro j f
    obtain ⟨x,hx⟩ := H.data_free (reverseIndex F j) (f.comp (fromReversedShadow F j))
    exact ⟨fromReversedShadow F j x,hx⟩

end Palette.ManuscriptIncidence

end SingletonTransfer
