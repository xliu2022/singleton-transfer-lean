module

public import SingletonTransfer.Palette.HigherFaceIndexMaps
public import SingletonTransfer.Palette.HigherFaceCodegreeFormula
public import SingletonTransfer.Regularity.ProfileSampling

/-!
# Restricting an actual face palette to an injected index set

The proper-face alphabets and every allowed local profile are pulled back
through exact finite equivalences. Uniform profile probabilities therefore
agree with the original palette on the image of every actual face or set.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.FacePalette

open scoped BigOperators
open Finset WeightedKernel Reduced.Sampling

universe u v w

attribute [local instance] Classical.propDecidable

variable {k : ℕ} {A : Type u} [Fintype A] [DecidableEq A]
  {B : Type v} [Fintype B] [DecidableEq B] {C : ProperFace k A → Type w}

def restrictIndices (P : FacePalette k A C) (f : B ↪ A) :
    FacePalette k B (indexAlphabet C f) where
  allowed e := (P.allowed (Face.map f e)).image (localProfileIndexEquiv f e).symm

omit [Fintype A] [DecidableEq A] in
@[simp] theorem mem_restrictIndices (P : FacePalette k A C) (f : B ↪ A)
    (e : Face k B) (p : LocalProfile (indexAlphabet C f) e) :
    p ∈ (P.restrictIndices f).allowed e ↔
      localProfileIndexEquiv f e p ∈ P.allowed (Face.map f e) := by
  simp only [restrictIndices, mem_image, Equiv.symm_apply_eq]
  exact exists_eq_right

variable [∀ J, Fintype (C J)]

omit [Fintype B] [DecidableEq B] in
theorem edgeProbability_uniform_eq_fraction (P : FacePalette k A C) (e : Face k A) :
    P.edgeProbability (fun J => uniformWeight (C J)) e =
      Regularity.ProfileMass.fraction (P.allowed e) := by
  rw [edgeProbability, ← mean_indicator, mean_pi_uniform_eq_average,
    Regularity.ProfileSampling.average_indicator]

theorem restrictIndices_edgeProbability_uniform (P : FacePalette k A C)
    (f : B ↪ A) (e : Face k B) :
    (P.restrictIndices f).edgeProbability (fun J => uniformWeight (indexAlphabet C f J)) e =
      P.edgeProbability (fun J => uniformWeight (C J)) (Face.map f e) := by
  rw [edgeProbability_uniform_eq_fraction, edgeProbability_uniform_eq_fraction]
  unfold Regularity.ProfileMass.fraction
  rw [restrictIndices, card_image_of_injective _ (localProfileIndexEquiv f e).symm.injective,
    Fintype.card_congr (localProfileIndexEquiv (C := C) f e)]

theorem restrictIndices_setProbability_uniform (P : FacePalette k A C)
    (f : B ↪ A) (E : Finset B) :
    (P.restrictIndices f).setProbability (fun J => uniformWeight (indexAlphabet C f J)) E =
      P.setProbability (fun J => uniformWeight (C J)) (E.image f) := by
  have hc : (E.image f).card = E.card := card_image_of_injective _ f.injective
  by_cases hE : E.card = k
  · rw [setProbability, dite_eq_left hE, setProbability, dite_eq_left (hc.trans hE)]
    have h := restrictIndices_edgeProbability_uniform P f ⟨E, hE⟩
    have he : Face.map f ⟨E, hE⟩ = (⟨E.image f, hc.trans hE⟩ : Face k A) :=
      Subtype.ext (map_eq_image f E)
    rwa [he] at h
  · have he : (E.image f).card ≠ k := by rwa [hc]
    simp only [setProbability, dite_eq_right hE, dite_eq_right he]

theorem restrictIndices_cofaceProbability_uniform (P : FacePalette k A C)
    (f : B ↪ A) (U : Finset B) (i : B) :
    (P.restrictIndices f).setProbability (fun J => uniformWeight (indexAlphabet C f J))
        (insert i U) =
      P.setProbability (fun J => uniformWeight (C J)) (insert (f i) (U.image f)) := by
  rw [restrictIndices_setProbability_uniform, image_insert]

end SingletonTransfer.FacePalette
