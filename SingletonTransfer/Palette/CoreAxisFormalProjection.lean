module

public import SingletonTransfer.Palette.CoreAxisTypes

/-! # Formal auxiliary copies and literal pinned coordinate projections -/

@[expose] public section

namespace SingletonTransfer.CoreAxis

open Finset

universe u v w z

variable {I : Type u} {B : I → Type v} {A : I → Type w} {Z : Type z}

abbrev AuxiliaryVertex (type : Z → TypeSpace B A) (i : I) :=
  {x : Z // ((type x).val i).isRight}

def formalType (type : Z → TypeSpace B A) (i : I) (u : AuxiliaryVertex type i) : A i :=
  ((type u.val).val i).getRight u.property

def formalProjection (type : Z → TypeSpace B A) (i : I) (x : Z) : B i ⊕ AuxiliaryVertex type i :=
  if h : ((type x).val i).isRight then Sum.inr ⟨x, h⟩
  else Sum.inl (((type x).val i).getLeft (by
    cases hx : (type x).val i with
    | inl b => rfl
    | inr a => exact False.elim (h (by rw [hx]; rfl))))

@[simp] theorem formalProjection_aux (type : Z → TypeSpace B A) (i : I)
    (u : AuxiliaryVertex type i) : formalProjection type i u.val = Sum.inr u := by
  simp only [formalProjection, u.property, dite_true]

@[simp] theorem formalProjection_type (type : Z → TypeSpace B A) (i : I) (x : Z) :
    Sum.map id (formalType type i) (formalProjection type i x) = (type x).val i := by
  unfold formalProjection
  split_ifs with h
  · exact Sum.inr_getRight _ h
  · change Sum.inl (_) = _
    exact Sum.inl_getLeft _ _

theorem formalProjection_eq_inr (type : Z → TypeSpace B A) (i : I) (x : Z)
    (u : AuxiliaryVertex type i) : formalProjection type i x = Sum.inr u ↔ x = u.val := by
  constructor
  · intro h
    unfold formalProjection at h
    split_ifs at h with hx
    · exact congrArg Subtype.val (Sum.inr.inj h)
  · intro h
    subst x
    exact formalProjection_aux type i u

theorem formalProjection_aux_separates (type : Z → TypeSpace B A) (i : I) (x y : Z)
    (hx : ((type x).val i).isRight) (hxy : formalProjection type i x = formalProjection type i y) :
    x = y := by
  let u : AuxiliaryVertex type i := ⟨x, hx⟩
  have he : formalProjection type i y = Sum.inr u := hxy.symm.trans (formalProjection_aux type i u)
  exact ((formalProjection_eq_inr type i y u).mp he).symm

variable [DecidableEq Z] [∀ i, DecidableEq (B i)]

@[simp] theorem mem_formalProjection_toRight (type : Z → TypeSpace B A) (i : I)
    (E : Finset Z) (u : AuxiliaryVertex type i) :
    u ∈ (E.image (formalProjection type i)).toRight ↔ u.val ∈ E := by
  simp only [mem_toRight, mem_image, formalProjection_eq_inr, exists_eq_right]

theorem formalProjection_toRight_subset (type : Z → TypeSpace B A) (i : I) (E : Finset Z) :
    (E.image (formalProjection type i)).toRight.image Subtype.val ⊆ E := by
  intro x hx
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
  exact (mem_formalProjection_toRight type i E u).mp hu

end SingletonTransfer.CoreAxis
