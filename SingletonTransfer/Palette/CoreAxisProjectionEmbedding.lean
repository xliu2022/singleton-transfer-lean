module

public import SingletonTransfer.Palette.CoreAxisFormalProjection
public import SingletonTransfer.Palette.CoreFaceRealizationLift
public import SingletonTransfer.Palette.FaceUniversalEmbedding

/-! # The finite colored test graph embeds into the actual realization product -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.CoreAxis

open Finset

universe u v w z y

attribute [local instance] Classical.propDecidable

variable {I : Type u} [Fintype I] [DecidableEq I] [Nonempty I]
  {B : I → Type v} {A : I → Type w}
  [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
  [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
  {s : ℕ} {C : ∀ i, ProperFace (s + 1) (A i) → Type z}
  {Z : Type y} [Fintype Z] [DecidableEq Z]

def formalLabels (type : Z → TypeSpace B A) (labels : Finset Z → Profiles C) (i : I)
    (S : Finset (AuxiliaryVertex type i)) : FacePalette.Profile (C i) :=
  labels (S.image Subtype.val) i

theorem profile_coordinate_edge (P : ∀ i, CoreFacePalette s (B i) (A i) (C i))
    (p : Profiles C) (E : Finset (TypeSpace B A)) (hE : E ∈ (profileGraph P p).edges) (i : I) :
    E.image (fun x => x.val i) ∈ ((P i).profileGraph (p i)).edges := by
  have h := (KGraph.coordinateHom (fun i => (P i).profileGraph (p i)) i).map_edge _
    (KGraph.mem_clone.mp hE).2
  simpa only [image_image, Function.comp_def, KGraph.coordinateHom_apply] using h

def formalHom (P : ∀ i, CoreFacePalette s (B i) (A i) (C i)) (H : KGraph (s + 1) Z)
    (type : Z → TypeSpace B A) (labels : Finset Z → Profiles C)
    (hvalid : ∀ E ∈ H.edges, ∃ p : Profiles C,
      E.image type ∈ (profileGraph P p).edges ∧ ∀ S ⊆ E, 2 ≤ S.card → labels S = p)
    (i : I) : KGraph.Hom H
      ((P i).realizationGraph (formalType type i) (formalLabels type labels i)) where
  toFun := formalProjection type i
  map_edge := by
    intro E hE
    obtain ⟨p, hp, hlabels⟩ := hvalid E hE
    have hcoord : E.image (fun x => (type x).val i) ∈ ((P i).profileGraph (p i)).edges := by
      simpa only [image_image, Function.comp_def] using profile_coordinate_edge P p _ hp i
    have himage : (E.image (formalProjection type i)).image (Sum.map id (formalType type i)) =
        E.image (fun x => (type x).val i) := by
      simp only [image_image, Function.comp_def, formalProjection_type]
    have hc : (E.image (formalProjection type i)).card = s + 1 := by
      have hu := card_image_le (s := E) (f := formalProjection type i)
      have hl := card_image_le (s := E.image (formalProjection type i))
        (f := Sum.map id (formalType type i))
      rw [himage, ((P i).profileGraph (p i)).uniform _ hcoord] at hl
      rw [H.uniform E hE] at hu
      omega
    apply (P i).realization_edge_of_profile (formalType type i) (formalLabels type labels i)
      _ hc (p i) (himage.symm ▸ hcoord)
    intro S hS hcS
    have hsub : S.image Subtype.val ⊆ E :=
      (image_subset_image hS).trans (formalProjection_toRight_subset type i E)
    have hcard : 2 ≤ (S.image Subtype.val).card := by
      rw [card_image_of_injective _ Subtype.val_injective]
      exact hcS
    exact congrFun (hlabels _ hsub hcard) i

def formalProductEmbedding (P : ∀ i, CoreFacePalette s (B i) (A i) (C i)) (H : KGraph (s + 1) Z)
    (type : Z → TypeSpace B A) (labels : Finset Z → Profiles C)
    (hvalid : ∀ E ∈ H.edges, ∃ p : Profiles C,
      E.image type ∈ (profileGraph P p).edges ∧ ∀ S ⊆ E, 2 ≤ S.card → labels S = p) :
    KGraph.Embedding H (KGraph.pi (fun i =>
      (P i).realizationGraph (formalType type i) (formalLabels type labels i))) :=
  KGraph.Embedding.intoPi (formalHom P H type labels hvalid) (by
    intro x y hxy
    obtain ⟨i, a, ha⟩ := (type x).property
    apply formalProjection_aux_separates type i x y
    · rw [ha]; rfl
    · exact hxy i)

end SingletonTransfer.CoreAxis
