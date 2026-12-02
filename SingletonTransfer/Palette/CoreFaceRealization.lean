module

public import SingletonTransfer.Palette.FaceRealization
public import SingletonTransfer.Palette.CoreFacePalette

/-! # Finite face realizations with a fixed core and literal mixed neighborhoods -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.CoreFacePalette

open Finset

universe u v w z y

attribute [local instance] Classical.propDecidable

variable {s : ℕ} {B : Type u} {A : Type v} {U : Type w} {V : Type z}
  [Fintype B] [DecidableEq B] [Fintype A] [DecidableEq A]
  [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
  {C : ProperFace (s + 1) A → Type y}

def realizationGraph (P : CoreFacePalette s B A C) (type : U → A)
    (labels : Finset U → FacePalette.Profile C) : KGraph (s + 1) (B ⊕ U) where
  edges := (P.core.edges.image (fun E => E.disjSum (∅ : Finset U))) ∪
    ((P.aux.realizationGraph type labels).edges.image (fun E => (∅ : Finset B).disjSum E)) ∪
    ((univ : Finset (Face s B)).biUnion fun S =>
      (univ.filter fun u => type u ∈ P.links S).image (fun u => S.val.disjSum {u}))
  uniform := by
    intro E hE
    rcases mem_union.mp hE with hE | hE
    · rcases mem_union.mp hE with hE | hE
      · obtain ⟨S, hS, rfl⟩ := mem_image.mp hE
        simp only [card_disjSum, card_empty, add_zero, P.core.uniform S hS]
      · obtain ⟨S, hS, rfl⟩ := mem_image.mp hE
        simp only [card_disjSum, card_empty, zero_add,
          (P.aux.realizationGraph type labels).uniform S hS]
    · obtain ⟨S, _, hS⟩ := mem_biUnion.mp hE
      obtain ⟨u, _, rfl⟩ := mem_image.mp hS
      simp only [card_disjSum, card_singleton, S.property]

theorem mem_realizationGraph (P : CoreFacePalette s B A C) (type : U → A)
    (labels : Finset U → FacePalette.Profile C) (E : Finset (B ⊕ U)) :
    E ∈ (P.realizationGraph type labels).edges ↔
      (∃ S ∈ P.core.edges, E = S.disjSum (∅ : Finset U)) ∨
      (∃ S ∈ (P.aux.realizationGraph type labels).edges, E = (∅ : Finset B).disjSum S) ∨
      ∃ (S : Face s B) (u : U), type u ∈ P.links S ∧ E = S.val.disjSum {u} := by
  simp only [realizationGraph, mem_union, mem_image, mem_biUnion, mem_univ, true_and, mem_filter]
  aesop

def realizationEmbedding (P : CoreFacePalette s B A C) {type : U → A} {type' : V → A}
    {labels : Finset U → FacePalette.Profile C} {labels' : Finset V → FacePalette.Profile C}
    (f : U ↪ V) (htype : ∀ u, type' (f u) = type u)
    (hlabels : ∀ S : Finset U, 2 ≤ S.card → labels' (S.image f) = labels S) :
    KGraph.Embedding (P.realizationGraph type labels) (P.realizationGraph type' labels') where
  toFun := Sum.map id f
  injective := Sum.map_injective.mpr ⟨Function.injective_id, f.injective⟩
  map_edge := by
    intro E hE
    rcases (P.mem_realizationGraph type labels E).mp hE with ⟨S, hS, rfl⟩ | ⟨S, hS, rfl⟩ | ⟨S, u, hu, rfl⟩
    · apply (P.mem_realizationGraph type' labels' _).mpr
      left
      exact ⟨S, hS, by ext x; cases x <;> simp⟩
    · apply (P.mem_realizationGraph type' labels' _).mpr
      right; left
      refine ⟨S.image f, (P.aux.realizationEmbedding f htype hlabels).map_edge S hS, ?_⟩
      ext x
      cases x <;> simp
    · apply (P.mem_realizationGraph type' labels' _).mpr
      right; right
      refine ⟨S, f u, by simpa only [htype] using hu, ?_⟩
      ext x
      cases x <;> simp [eq_comm]

@[simp] theorem realizationEmbedding_core (P : CoreFacePalette s B A C)
    {type : U → A} {type' : V → A}
    {labels : Finset U → FacePalette.Profile C} {labels' : Finset V → FacePalette.Profile C}
    (f : U ↪ V) (htype : ∀ u, type' (f u) = type u)
    (hlabels : ∀ S : Finset U, 2 ≤ S.card → labels' (S.image f) = labels S) (b : B) :
    P.realizationEmbedding f htype hlabels (Sum.inl b) = Sum.inl b := rfl

end SingletonTransfer.CoreFacePalette
