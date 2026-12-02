module

public import SingletonTransfer.Palette.HigherFaceSampling
public import SingletonTransfer.Hypergraph.ProductEmbedding
public import Mathlib.Data.Finset.Sum

/-! # Face palettes with a prescribed core and literal extension neighborhoods -/

@[expose] public section

noncomputable section

namespace SingletonTransfer

universe u v w

structure CoreFacePalette (s : ℕ) (B : Type u) (A : Type v)
    (C : ProperFace (s + 1) A → Type w) where
  aux : FacePalette (s + 1) A C
  core : KGraph (s + 1) B
  links : Face s B → Finset A

namespace CoreFacePalette

open Finset

attribute [local instance] Classical.propDecidable

variable {s : ℕ} {B : Type u} {A : Type v}
  [Fintype B] [DecidableEq B] [Fintype A] [DecidableEq A]
  {C : ProperFace (s + 1) A → Type w}

def profileGraph (P : CoreFacePalette s B A C) (p : FacePalette.Profile C) :
    KGraph (s + 1) (B ⊕ A) where
  edges := ((P.core.edges.image fun E => E.disjSum ∅) ∪
      ((P.aux.graphOfProfile p).edges.image fun E => (∅ : Finset B).disjSum E)) ∪
    univ.biUnion (fun U : Face s B => (P.links U).image fun a => U.val.disjSum {a})
  uniform := by
    intro E hE
    rcases mem_union.mp hE with hE | hE
    · rcases mem_union.mp hE with hE | hE
      · obtain ⟨U, hU, rfl⟩ := mem_image.mp hE
        simpa only [card_disjSum, card_empty, add_zero] using P.core.uniform U hU
      · obtain ⟨U, hU, rfl⟩ := mem_image.mp hE
        simpa only [card_disjSum, card_empty, zero_add] using (P.aux.graphOfProfile p).uniform U hU
    · obtain ⟨U, _, hU⟩ := mem_biUnion.mp hE
      obtain ⟨a, _, rfl⟩ := mem_image.mp hU
      rw [card_disjSum, U.property, card_singleton]

theorem mem_profileGraph (P : CoreFacePalette s B A C) (p : FacePalette.Profile C)
    (E : Finset (B ⊕ A)) : E ∈ (P.profileGraph p).edges ↔
      (∃ U ∈ P.core.edges, U.disjSum (∅ : Finset A) = E) ∨
      (∃ U ∈ (P.aux.graphOfProfile p).edges, (∅ : Finset B).disjSum U = E) ∨
      ∃ U : Face s B, ∃ a ∈ P.links U, U.val.disjSum {a} = E := by
  simp only [profileGraph, mem_union, mem_image, mem_biUnion, mem_univ, true_and]
  exact or_assoc

theorem core_edge (P : CoreFacePalette s B A C) (p : FacePalette.Profile C)
    {E : Finset B} (hE : E ∈ P.core.edges) :
    E.disjSum (∅ : Finset A) ∈ (P.profileGraph p).edges :=
  (P.mem_profileGraph p _).mpr (Or.inl ⟨E, hE, rfl⟩)

theorem aux_edge (P : CoreFacePalette s B A C) (p : FacePalette.Profile C)
    {E : Finset A} (hE : E ∈ (P.aux.graphOfProfile p).edges) :
    (∅ : Finset B).disjSum E ∈ (P.profileGraph p).edges :=
  (P.mem_profileGraph p _).mpr (Or.inr (Or.inl ⟨E, hE, rfl⟩))

theorem mixed_edge (P : CoreFacePalette s B A C) (p : FacePalette.Profile C)
    (U : Face s B) {a : A} (ha : a ∈ P.links U) :
    U.val.disjSum {a} ∈ (P.profileGraph p).edges :=
  (P.mem_profileGraph p _).mpr (Or.inr (Or.inr ⟨U, a, ha, rfl⟩))

def coreEmbedding (P : CoreFacePalette s B A C) (p : FacePalette.Profile C) :
    KGraph.Embedding P.core (P.profileGraph p) where
  toFun := Sum.inl
  injective := Sum.inl_injective
  map_edge := by
    intro E hE
    have he : E.image Sum.inl = E.disjSum (∅ : Finset A) := by ext x; cases x <;> simp
    rw [he]
    exact P.core_edge p hE

def auxEmbedding (P : CoreFacePalette s B A C) (p : FacePalette.Profile C) :
    KGraph.Embedding (P.aux.graphOfProfile p) (P.profileGraph p) where
  toFun := Sum.inr
  injective := Sum.inr_injective
  map_edge := by
    intro E hE
    have he : E.image Sum.inr = (∅ : Finset B).disjSum E := by ext x; cases x <;> simp
    rw [he]
    exact P.aux_edge p hE

theorem aux_edge_iff (P : CoreFacePalette s B A C) (p : FacePalette.Profile C)
    (hs : 0 < s) (E : Finset A) :
    (∅ : Finset B).disjSum E ∈ (P.profileGraph p).edges ↔ E ∈ (P.aux.graphOfProfile p).edges := by
  constructor
  · intro hE
    rcases (P.mem_profileGraph p _).mp hE with ⟨U, hU, he⟩ | ⟨U, hU, he⟩ | ⟨U, a, _, he⟩
    · have hzero : U = ∅ := by simpa only [toLeft_disjSum] using congrArg Finset.toLeft he
      have hcard := P.core.uniform U hU
      rw [hzero, card_empty] at hcard
      omega
    · have hUE : U = E := by simpa only [toRight_disjSum] using congrArg Finset.toRight he
      exact hUE ▸ hU
    · have hzero : U.val = ∅ := by simpa only [toLeft_disjSum] using congrArg Finset.toLeft he
      have hcard := U.property
      rw [hzero, card_empty] at hcard
      omega
  · exact P.aux_edge p

end CoreFacePalette

end SingletonTransfer
