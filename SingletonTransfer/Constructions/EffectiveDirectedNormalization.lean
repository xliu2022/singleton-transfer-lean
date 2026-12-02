module

public import SingletonTransfer.Density.DirectedNormalization

/-! Computable canonical labels for finite families with explicit encodings. -/

@[expose] public section

namespace SingletonTransfer

open Palette DirectedDensity

namespace EffectiveDirectedNormalization

universe u v
variable {ι : Type u} [Fintype ι] [Nonempty ι] [Encodable ι]
  {C : ι → Type v} [∀ i, Fintype (C i)] [∀ i, Encodable (C i)]

def variableFamily (F : ∀ i, Palette 3 (C i))
    (hR : ∀ i, (F i).Rainbow) (hF : ∀ i, (F i).tuples.Nonempty) :
    FiniteVariableDirectedFamily where
  size := Fintype.card ι
  size_pos := Fintype.card_pos
  order j := Fintype.card (C ((MixedTree.encodedEquivFin ι).symm j))
  order_pos j := by
    obtain ⟨t,_⟩ := hF ((MixedTree.encodedEquivFin ι).symm j)
    exact Fintype.card_pos_iff.mpr ⟨t 0⟩
  relation j := (F ((MixedTree.encodedEquivFin ι).symm j)).image
    (MixedTree.encodedEquivFin (C ((MixedTree.encodedEquivFin ι).symm j)))
  rainbow j := (hR _).image (MixedTree.encodedEquivFin _).injective
  has_tuple j := (hF _).image _

theorem density_variableFamily (F : ∀ i, Palette 3 (C i))
    (hR : ∀ i, (F i).Rainbow) (hF : ∀ i, (F i).tuples.Nonempty) :
    density (variableFamily F hR hF).relation = density F := by
  change density (fun j => (F ((MixedTree.encodedEquivFin ι).symm j)).image
    (MixedTree.encodedEquivFin (C ((MixedTree.encodedEquivFin ι).symm j)))) = _
  rw [density_image _ (fun j => hF ((MixedTree.encodedEquivFin ι).symm j))
    (fun j => MixedTree.encodedEquivFin (C ((MixedTree.encodedEquivFin ι).symm j)))]
  exact density_reindex_surjective F hF (MixedTree.encodedEquivFin ι).symm (MixedTree.encodedEquivFin ι).symm.surjective


theorem variableFamily_order (F : ∀ i, Palette 3 (C i))
    (hR : ∀ i, (F i).Rainbow) (hF : ∀ i, (F i).tuples.Nonempty)
    (j : Fin (variableFamily F hR hF).size) :
    (variableFamily F hR hF).order j =
      Fintype.card (C ((MixedTree.encodedEquivFin ι).symm j)) := rfl

theorem outside_original_of_encoded (F : ∀ i, Palette 3 (C i))
    (hR : ∀ i, (F i).Rainbow) (hF : ∀ i, (F i).tuples.Nonempty)
    {W : Type*} (P : Palette 3 W) (q : ℕ)
    (hout : ¬ Nonempty (JoinPartition (variableFamily F hR hF).relation P (Fin q))) :
    ¬ Nonempty (JoinPartition F P (Fin q)) := by
  rintro ⟨H⟩
  apply hout
  refine ⟨⟨H.color,H.independent,?_⟩⟩
  intro j f
  let i := (MixedTree.encodedEquivFin ι).symm j
  let e := MixedTree.encodedEquivFin (C i)
  obtain ⟨v,hv⟩ := H.data_free i (f.comp (imageEquivEmbedding (F i) e))
  exact ⟨e v,hv⟩

end EffectiveDirectedNormalization
end SingletonTransfer
