module

public import SingletonTransfer.Palette.HigherFaces
public import Mathlib.Data.Finset.Preimage

/-!
# Exact proper-face and local-profile maps along an index injection

Every proper subface of an image edge has a unique preimage. Thus the
entire dependent local profile is carried by a genuine equivalence.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.FacePalette

open Finset

universe u v w

attribute [local instance] Classical.propDecidable

variable {k : ℕ} {A : Type u} {B : Type v} {C : ProperFace k A → Type w}

def properFaceMap (f : B ↪ A) : ProperFace k B ↪ ProperFace k A where
  toFun J := ⟨J.val.map f, by simpa only [card_map] using J.property⟩
  inj' := by
    intro J K h
    exact Subtype.ext (map_injective f (congrArg Subtype.val h))

@[simp] theorem properFaceMap_val (f : B ↪ A) (J : ProperFace k B) :
    (properFaceMap f J).val = J.val.map f := rfl

@[simp] theorem properFaceMap_card (f : B ↪ A) (J : ProperFace k B) :
    (properFaceMap f J).val.card = J.val.card := card_map _

abbrev indexAlphabet (C : ProperFace k A → Type w) (f : B ↪ A)
    (J : ProperFace k B) := C (properFaceMap f J)

def localIndexEmbedding (f : B ↪ A) (e : Face k B) :
    LocalFace e ↪ LocalFace (Face.map f e) where
  toFun J := ⟨properFaceMap f J.val, map_subset_map.mpr J.property⟩
  inj' := by
    intro J K h
    exact Subtype.ext ((properFaceMap f).injective (congrArg Subtype.val h))

theorem localIndexEmbedding_surjective (f : B ↪ A) (e : Face k B) :
    Function.Surjective (localIndexEmbedding f e) := by
  intro J
  obtain ⟨K, hKe, hKJ⟩ := subset_map_iff.mp J.property
  have hKcard : K.card = J.val.val.card := by rw [hKJ, card_map]
  let K' : ProperFace k B := ⟨K, by rw [hKcard]; exact J.val.property⟩
  refine ⟨⟨K', hKe⟩, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  exact hKJ.symm

def localIndexEquiv (f : B ↪ A) (e : Face k B) :
    LocalFace e ≃ LocalFace (Face.map f e) :=
  Equiv.ofBijective (localIndexEmbedding f e)
    ⟨(localIndexEmbedding f e).injective, localIndexEmbedding_surjective f e⟩

@[simp] theorem localIndexEquiv_apply (f : B ↪ A) (e : Face k B) (J : LocalFace e) :
    localIndexEquiv f e J = localIndexEmbedding f e J := rfl

def localProfileIndexEquiv (f : B ↪ A) (e : Face k B) :
    LocalProfile (indexAlphabet C f) e ≃ LocalProfile C (Face.map f e) :=
  Equiv.piCongrLeft (fun J : LocalFace (Face.map f e) => C J.val) (localIndexEquiv f e)

@[simp] theorem localProfileIndexEquiv_symm_apply (f : B ↪ A) (e : Face k B)
    (p : LocalProfile C (Face.map f e)) (J : LocalFace e) :
    (localProfileIndexEquiv f e).symm p J = p (localIndexEmbedding f e J) := rfl

def indexRestrictProfile (f : B ↪ A) (p : Profile C) : Profile (indexAlphabet C f) :=
  fun J => p (properFaceMap f J)

theorem localProfileIndexEquiv_restrict (f : B ↪ A) (p : Profile C) (e : Face k B) :
    localProfileIndexEquiv f e (restrict _ (indexRestrictProfile f p) e) =
      restrict C p (Face.map f e) := by
  apply (localProfileIndexEquiv f e).symm.injective
  rw [Equiv.symm_apply_apply]
  rfl

def extendDependent {X : Type u} {Y : Type v} {D : Y → Type w}
    (f : X ↪ Y) (p : ∀ x, D (f x)) (default : ∀ y, D y) : ∀ y, D y :=
  fun y => if h : ∃ x, f x = y then h.choose_spec ▸ p h.choose else default y

private theorem extendDependent_apply {X : Type u} {Y : Type v} {D : Y → Type w}
    (f : X ↪ Y) (p : ∀ x, D (f x)) (default : ∀ y, D y) (x : X) :
    extendDependent f p default (f x) = p x := by
  unfold extendDependent
  rw [dite_eq_left (show ∃ z, f z = f x from ⟨x, rfl⟩)]
  generalize_proofs h hcast
  have hx : h.choose = x := f.injective h.choose_spec
  exact eq_of_heq ((eqRec_heq hcast (p h.choose)).trans (congr_arg_heq p hx))

variable [∀ J, Nonempty (C J)]

def indexExtendProfile (f : B ↪ A) (p : Profile (indexAlphabet C f)) : Profile C :=
  extendDependent (properFaceMap f) p (fun _ => Classical.choice inferInstance)

@[simp] theorem indexExtendProfile_apply (f : B ↪ A)
    (p : Profile (indexAlphabet C f)) (J : ProperFace k B) :
    indexExtendProfile f p (properFaceMap f J) = p J :=
  extendDependent_apply _ _ _ _

@[simp] theorem indexRestrictProfile_extend (f : B ↪ A)
    (p : Profile (indexAlphabet C f)) : indexRestrictProfile f (indexExtendProfile f p) = p := by
  funext J
  exact indexExtendProfile_apply f p J

theorem localProfileIndexEquiv_extend (f : B ↪ A)
    (p : Profile (indexAlphabet C f)) (e : Face k B) :
    localProfileIndexEquiv f e (restrict _ p e) =
      restrict C (indexExtendProfile f p) (Face.map f e) := by
  rw [← localProfileIndexEquiv_restrict f (indexExtendProfile f p) e,
    indexRestrictProfile_extend]

end SingletonTransfer.FacePalette
