module

public import SingletonTransfer.Palette.HigherFaceSampling
public import SingletonTransfer.Hypergraph.Blowup

/-! # Actual finite face-palette realizations and their compatible embeddings

Each actual auxiliary face stores a full profile as a redundant finite
encoding. Only the component indexed by that face's type set is read.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.FacePalette

open Finset

universe u v w z

attribute [local instance] Classical.propDecidable

variable {k : ℕ} {A : Type u} [Fintype A] [DecidableEq A]
  {C : ProperFace k A → Type v}
  {U : Type w} [Fintype U] [DecidableEq U]
  {V : Type z} [Fintype V] [DecidableEq V]

def HasFaceProfile (type : U → A) (labels : Finset U → Profile C)
    (E : Finset U) (p : Profile C) : Prop :=
  ∀ (J : ProperFace k A) (S : Finset U), S ⊆ E → S.image type = J.val → labels S J = p J

def RealizationAllows (P : FacePalette k A C) (type : U → A)
    (labels : Finset U → Profile C) (E : Finset U) : Prop :=
  E.card = k ∧ ∃ p : Profile C,
    E.image type ∈ (P.graphOfProfile p).edges ∧ HasFaceProfile type labels E p

def realizationGraph (P : FacePalette k A C) (type : U → A)
    (labels : Finset U → Profile C) : KGraph k U where
  edges := univ.filter (P.RealizationAllows type labels)
  uniform := fun _ h => (mem_filter.mp h).2.1

omit [DecidableEq U] in
@[simp] theorem mem_realizationGraph (P : FacePalette k A C) (type : U → A)
    (labels : Finset U → Profile C) (E : Finset U) :
    E ∈ (P.realizationGraph type labels).edges ↔ P.RealizationAllows type labels E := by
  simp only [realizationGraph, mem_filter, mem_univ, true_and]

omit [Fintype U] [Fintype V] [DecidableEq U] in
theorem RealizationAllows.map {P : FacePalette k A C} {type : U → A} {type' : V → A}
    {labels : Finset U → Profile C} {labels' : Finset V → Profile C}
    (f : U ↪ V) (htype : ∀ u, type' (f u) = type u)
    (hlabels : ∀ S : Finset U, 2 ≤ S.card → labels' (S.image f) = labels S)
    {E : Finset U} (hE : P.RealizationAllows type labels E) :
    P.RealizationAllows type' labels' (E.image f) := by
  obtain ⟨hc, p, hp, hprofile⟩ := hE
  refine ⟨by rw [card_image_of_injective _ f.injective, hc], p, ?_, ?_⟩
  · simpa only [image_image, Function.comp_def, htype] using hp
  · intro J S' hS' he
    obtain ⟨S, hS, hSS'⟩ := subset_image_iff.mp hS'
    have htypes : S.image type = J.val := by
      rw [← hSS', image_image] at he
      simpa only [Function.comp_def, htype] using he
    have hcard : 2 ≤ S.card := by
      have hh := card_image_le (s := S) (f := type)
      rw [htypes] at hh
      exact J.property.1.trans hh
    rw [← hSS', hlabels S hcard]
    exact hprofile J S hS htypes

def realizationEmbedding (P : FacePalette k A C) {type : U → A} {type' : V → A}
    {labels : Finset U → Profile C} {labels' : Finset V → Profile C}
    (f : U ↪ V) (htype : ∀ u, type' (f u) = type u)
    (hlabels : ∀ S : Finset U, 2 ≤ S.card → labels' (S.image f) = labels S) :
    KGraph.Embedding (P.realizationGraph type labels) (P.realizationGraph type' labels') where
  toFun := f
  injective := f.injective
  map_edge := by
    intro E hE
    exact (mem_realizationGraph P type' labels' _).mpr
      (((mem_realizationGraph P type labels E).mp hE).map f htype hlabels)

end SingletonTransfer.FacePalette
