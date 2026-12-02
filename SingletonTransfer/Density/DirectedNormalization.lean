module

public import SingletonTransfer.Constructions.DirectedNormalization
public import SingletonTransfer.Density.DirectedHomomorphism
public import SingletonTransfer.Density.DirectedFamilyTransport

/-! Directed density and actual transports for unequal source orders, including isolates. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer

open Palette DirectedDensity

theorem FiniteVariableDirectedFamily.density_normalize (F : FiniteVariableDirectedFamily) :
    density F.normalize.relation = density F.relation := by
  apply le_antisymm
  · exact density_le_of_homs F.relation F.normalize.relation F.has_tuple F.rainbow
      F.normalize.has_tuple (fun i => ⟨i,⟨F.normalizeHomBack i⟩⟩)
  · exact density_le_of_embeddings F.relation F.normalize.relation F.has_tuple
      (fun i => ⟨i,⟨F.normalizeEmbedding i⟩⟩)

namespace DirectedNormalization

universe u v
variable {ι : Type u} [Fintype ι] [Nonempty ι]
  {C : ι → Type v} [∀ i, Fintype (C i)]

def variableFamily (F : ∀ i, Palette 3 (C i))
    (hR : ∀ i, (F i).Rainbow) (hF : ∀ i, (F i).tuples.Nonempty) :
    FiniteVariableDirectedFamily where
  size := Fintype.card ι
  size_pos := Fintype.card_pos
  order j := Fintype.card (C ((Fintype.equivFin ι).symm j))
  order_pos j := by
    obtain ⟨t,_⟩ := hF ((Fintype.equivFin ι).symm j)
    exact Fintype.card_pos_iff.mpr ⟨t 0⟩
  relation j := (F ((Fintype.equivFin ι).symm j)).image
    (Fintype.equivFin (C ((Fintype.equivFin ι).symm j)))
  rainbow j := (hR _).image (Fintype.equivFin _).injective
  has_tuple j := (hF _).image _

theorem density_variableFamily (F : ∀ i, Palette 3 (C i))
    (hR : ∀ i, (F i).Rainbow) (hF : ∀ i, (F i).tuples.Nonempty) :
    density (variableFamily F hR hF).relation = density F := by
  change density (fun j => (F ((Fintype.equivFin ι).symm j)).image
    (Fintype.equivFin (C ((Fintype.equivFin ι).symm j)))) = _
  rw [density_image _ (fun j => hF ((Fintype.equivFin ι).symm j))
    (fun j => Fintype.equivFin (C ((Fintype.equivFin ι).symm j)))]
  exact density_reindex_surjective F hF (Fintype.equivFin ι).symm (Fintype.equivFin ι).symm.surjective

def normalize (F : ∀ i, Palette 3 (C i))
    (hR : ∀ i, (F i).Rainbow) (hF : ∀ i, (F i).tuples.Nonempty) : FiniteDirectedFamily :=
  (variableFamily F hR hF).normalize

theorem density_normalize (F : ∀ i, Palette 3 (C i))
    (hR : ∀ i, (F i).Rainbow) (hF : ∀ i, (F i).tuples.Nonempty) :
    density (normalize F hR hF).relation = density F := by
  rw [normalize,FiniteVariableDirectedFamily.density_normalize,density_variableFamily]

theorem exists_original_embedding (F : ∀ i, Palette 3 (C i))
    (hR : ∀ i, (F i).Rainbow) (hF : ∀ i, (F i).tuples.Nonempty)
    (j : Fin (normalize F hR hF).size) :
    ∃ i, Nonempty (Embedding (F i) ((normalize F hR hF).relation j)) := by
  let i := (Fintype.equivFin ι).symm j
  refine ⟨i,⟨((variableFamily F hR hF).normalizeEmbedding j).comp ?_⟩⟩
  exact imageEquivEmbedding (F i) (Fintype.equivFin (C i))

theorem exists_original_hom_back (F : ∀ i, Palette 3 (C i))
    (hR : ∀ i, (F i).Rainbow) (hF : ∀ i, (F i).tuples.Nonempty) (i : ι) :
    ∃ j, Nonempty (Hom ((normalize F hR hF).relation j) (F i)) := by
  obtain ⟨j,hj⟩ := (Fintype.equivFin ι).symm.surjective i
  subst i
  exact ⟨j,⟨(imageEquivInverseEmbedding (F _) (Fintype.equivFin _)).toHom.comp
    ((variableFamily F hR hF).normalizeHomBack j)⟩⟩

end DirectedNormalization
end SingletonTransfer
