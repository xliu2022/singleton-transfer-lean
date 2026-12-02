module

public import SingletonTransfer.Palette.CoreAxisUniversalEmbedding

/-!
# Coloured patterns with an independent label on every actual face

Labels are attached to actual vertex subsets. Two distinct faces with the
same tuple of types may therefore have different indices. The complete
profile stored at a face is redundant: a realization reads only the
component indexed by that face's auxiliary type set.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.CoreAxis

open Finset

universe u v w z y x

attribute [local instance] Classical.propDecidable

variable {I : Type u} [Fintype I] [DecidableEq I] [Nonempty I]
  {B : I → Type v} {A : I → Type w}
  [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
  [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
  {s : ℕ} {C : ∀ i, ProperFace (s + 1) (A i) → Type z}
  {V : Type y} [Fintype V] [DecidableEq V]
  {W : Type x} [Fintype W] [DecidableEq W]

/-- All coordinate edges are checked in literal pinned realizations, using
the independently specified labels on the actual faces of the pattern. -/
def ColouredPattern (P : ∀ i, CoreFacePalette s (B i) (A i) (C i))
    (H : KGraph (s + 1) V) (type : V → TypeSpace B A)
    (labels : Finset V → Profiles C) : Prop :=
  ∀ i E, E ∈ H.edges → E.image (formalProjection type i) ∈
    ((P i).realizationGraph (formalType type i) (formalLabels type labels i)).edges

def ColouredPattern.coordinateHom
    {P : ∀ i, CoreFacePalette s (B i) (A i) (C i)}
    {H : KGraph (s + 1) V} {type : V → TypeSpace B A}
    {labels : Finset V → Profiles C} (h : ColouredPattern P H type labels) (i : I) :
    KGraph.Hom H ((P i).realizationGraph (formalType type i) (formalLabels type labels i)) where
  toFun := formalProjection type i
  map_edge := h i

def mapFormalAux {type : V → TypeSpace B A} {type' : W → TypeSpace B A}
    (f : V ↪ W) (ht : ∀ v, type' (f v) = type v) (i : I) :
    AuxiliaryVertex type i ↪ AuxiliaryVertex type' i where
  toFun u := ⟨f u.val, by simpa only [ht] using u.property⟩
  inj' := by
    intro u v h
    exact Subtype.ext (f.injective (congrArg Subtype.val h))

omit [Fintype I] [DecidableEq I] [Nonempty I]
  [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
  [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
  [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] in
theorem formalType_mapFormalAux
    {type : V → TypeSpace B A} {type' : W → TypeSpace B A}
    (f : V ↪ W) (ht : ∀ v, type' (f v) = type v) (i : I)
    (u : AuxiliaryVertex type i) :
    formalType type' i (mapFormalAux f ht i u) = formalType type i u := by
  change ((type' (f u.val)).val i).getRight _ = ((type u.val).val i).getRight _
  simp only [ht]

omit [Fintype I] [DecidableEq I] [Nonempty I]
  [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
  [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
  [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] in
theorem mapFormalAux_projection
    {type : V → TypeSpace B A} {type' : W → TypeSpace B A}
    (f : V ↪ W) (ht : ∀ v, type' (f v) = type v) (i : I) (v : V) :
    Sum.map id (mapFormalAux f ht i) (formalProjection type i v) =
      formalProjection type' i (f v) := by
  unfold formalProjection
  simp only [ht]
  split_ifs with h
  · rfl
  · rfl

omit [Fintype I] [DecidableEq I] [Nonempty I]
  [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
  [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
  [Fintype V] [Fintype W] in
theorem formalLabels_mapFormalAux
    {type : V → TypeSpace B A} {type' : W → TypeSpace B A}
    {labels : Finset V → Profiles C} {labels' : Finset W → Profiles C}
    (f : V ↪ W) (ht : ∀ v, type' (f v) = type v)
    (hl : ∀ S : Finset V, 2 ≤ S.card → labels' (S.image f) = labels S)
    (i : I) (S : Finset (AuxiliaryVertex type i)) (hS : 2 ≤ S.card) :
    formalLabels type' labels' i (S.image (mapFormalAux f ht i)) =
      formalLabels type labels i S := by
  unfold formalLabels
  have hc : 2 ≤ (S.image Subtype.val).card := by
    rw [card_image_of_injective _ Subtype.val_injective]
    exact hS
  have he : (S.image (mapFormalAux f ht i)).image Subtype.val =
      (S.image Subtype.val).image f := by
    rw [image_image, image_image]
    rfl
  rw [he, hl _ hc]

omit [Fintype I] [DecidableEq I] [Nonempty I] in
/-- An injective map preserving each actual face label preserves the
coordinate edge rules, without requiring a common typed profile. -/
theorem colouredPattern_image_edge
    {P : ∀ i, CoreFacePalette s (B i) (A i) (C i)}
    {H : KGraph (s + 1) V} {type : V → TypeSpace B A}
    {labels : Finset V → Profiles C} (h : ColouredPattern P H type labels)
    {type' : W → TypeSpace B A} {labels' : Finset W → Profiles C}
    (f : V ↪ W) (ht : ∀ v, type' (f v) = type v)
    (hl : ∀ S : Finset V, 2 ≤ S.card → labels' (S.image f) = labels S)
    (i : I) (E : Finset V) (hE : E ∈ H.edges) :
    (E.image f).image (formalProjection type' i) ∈
      ((P i).realizationGraph (formalType type' i) (formalLabels type' labels' i)).edges := by
  let g := (P i).realizationEmbedding (mapFormalAux f ht i)
    (formalType_mapFormalAux f ht i) (formalLabels_mapFormalAux f ht hl i)
  have hg := g.map_edge _ (h i E hE)
  change (E.image (formalProjection type i)).image (Sum.map id (mapFormalAux f ht i)) ∈
    ((P i).realizationGraph (formalType type' i) (formalLabels type' labels' i)).edges at hg
  simpa only [image_image, Function.comp_def, mapFormalAux_projection] using hg

/-- Universality supplies actual injective product embeddings for arbitrary
coloured patterns, including repeated types and fixed core projections. -/
theorem ColouredPattern.embedding_in_universal_product
    {P : ∀ i, CoreFacePalette s (B i) (A i) (C i)}
    {H : KGraph (s + 1) V} {type : V → TypeSpace B A}
    {labels : Finset V → Profiles C} (h : ColouredPattern P H type labels)
    {N : ℕ} (hN : Fintype.card V ≤ N)
    {U : I → Type x} [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)]
    (t : ∀ i, U i → A i) (cells : ∀ i, Finset (U i) → FacePalette.Profile (C i))
    (hU : ∀ i, FacePalette.Universal N (t i) (cells i)) :
    Nonempty (KGraph.Embedding H
      (KGraph.pi (fun i => (P i).realizationGraph (t i) (cells i)))) := by
  have hcard (i : I) : Fintype.card (AuxiliaryVertex type i) ≤ N :=
    (Fintype.card_subtype_le _).trans hN
  choose f ht hc using fun i => (hU i).on_finite (hcard i)
    (formalType type i) (formalLabels type labels i)
  let g (i : I) := (P i).realizationEmbedding (f i) (ht i) (hc i)
  refine ⟨KGraph.Embedding.intoPi (fun i => (g i).toHom.comp (h.coordinateHom i)) ?_⟩
  intro a b hab
  obtain ⟨i, x, hx⟩ := (type a).property
  apply formalProjection_aux_separates type i a b
  · rw [hx]; rfl
  · exact (g i).injective (hab i)

end SingletonTransfer.CoreAxis
