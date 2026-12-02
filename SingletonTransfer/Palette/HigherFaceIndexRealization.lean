module

public import SingletonTransfer.Palette.HigherFaceIndexRestriction
public import SingletonTransfer.Palette.FaceRealization

/-!
# Every restricted-index realization is an actual original realization

The index injection is composed with the original type map. Every stored
proper-face label is extended once along that injection, so all shared
actual faces retain exactly the same labels. The identity vertex map then
embeds the entire finite realization into the original palette realization.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.FacePalette

open Finset

universe u v w z

attribute [local instance] Classical.propDecidable

variable {k : ℕ} {A : Type u} [Fintype A] [DecidableEq A]
  {B : Type v} [Fintype B] [DecidableEq B] {C : ProperFace k A → Type w}
  [∀ J, Nonempty (C J)]

theorem restrictIndices_graphOfProfile (P : FacePalette k A C) (f : B ↪ A)
    (p : Profile (indexAlphabet C f)) {E : Finset B}
    (hE : E ∈ ((P.restrictIndices f).graphOfProfile p).edges) :
    E.image f ∈ (P.graphOfProfile (indexExtendProfile f p)).edges := by
  let e : Face k B := ⟨E, ((P.restrictIndices f).graphOfProfile p).uniform E hE⟩
  have h := ((P.restrictIndices f).mem_graphOfProfile p e).mp hE
  rw [mem_restrictIndices, localProfileIndexEquiv_extend] at h
  have h' := (P.mem_graphOfProfile (indexExtendProfile f p) (Face.map f e)).mpr h
  simpa only [Face.map_val, map_eq_image] using h'

variable {U : Type z} [Fintype U] [DecidableEq U]

omit [Fintype U] [DecidableEq U] in
theorem RealizationAllows.of_restrictIndices {P : FacePalette k A C} (f : B ↪ A)
    {type : U → B} {labels : Finset U → Profile (indexAlphabet C f)} {E : Finset U}
    (hE : (P.restrictIndices f).RealizationAllows type labels E) :
    P.RealizationAllows (f ∘ type) (fun S => indexExtendProfile f (labels S)) E := by
  obtain ⟨hc, p, hp, hprofile⟩ := hE
  refine ⟨hc, indexExtendProfile f p, ?_, ?_⟩
  · rw [← image_image]
    exact P.restrictIndices_graphOfProfile f p hp
  · intro K S hSE hSK
    have hcard : (S.image type).card = K.val.card := by
      rw [← hSK, ← image_image, card_image_of_injective _ f.injective]
    let J : ProperFace k B := ⟨S.image type, by rw [hcard]; exact K.property⟩
    have hJK : properFaceMap f J = K := by
      apply Subtype.ext
      simpa only [properFaceMap_val, J, map_eq_image, image_image] using hSK
    rw [← hJK]
    simpa only [indexExtendProfile_apply] using hprofile J S hSE rfl

def restrictIndicesRealizationEmbedding (P : FacePalette k A C) (f : B ↪ A)
    (type : U → B) (labels : Finset U → Profile (indexAlphabet C f)) :
    KGraph.Embedding ((P.restrictIndices f).realizationGraph type labels)
      (P.realizationGraph (f ∘ type) (fun S => indexExtendProfile f (labels S))) where
  toFun := id
  injective := Function.injective_id
  map_edge := by
    intro E hE
    rw [image_id]
    exact (P.mem_realizationGraph _ _ E).mpr
      (((P.restrictIndices f).mem_realizationGraph _ _ E).mp hE |>.of_restrictIndices f)

end SingletonTransfer.FacePalette
