module

public import SingletonTransfer.Palette.FaceRealizationUniversal

/-! # Universal realizations accept every finite auxiliary vertex type -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.FacePalette

open Finset

universe u v w z

variable {k N : ℕ} {A : Type u} [Fintype A] [DecidableEq A]
  {C : ProperFace k A → Type v} [∀ J, Fintype (C J)]
  {U : Type w} [Fintype U] [DecidableEq U]
  {V : Type z} [Fintype V] [DecidableEq V]
  {type : U → A} {labels : Finset U → Profile C}

omit [Fintype A] [DecidableEq A] [∀ J, Fintype (C J)] in
theorem Universal.on_finite (hU : Universal N type labels) (hV : Fintype.card V ≤ N)
    (t : V → A) (cells : Finset V → Profile C) :
    ∃ f : V ↪ U, (∀ v, type (f v) = t v) ∧
      ∀ S : Finset V, 2 ≤ S.card → labels (S.image f) = cells S := by
  classical
  let e := Fintype.equivFin V
  obtain ⟨f, ht, hc⟩ := hU (Fintype.card V) hV (fun j => t (e.symm j))
    (fun S => cells (S.image e.symm))
  refine ⟨e.toEmbedding.trans f, ?_, ?_⟩
  · intro v
    change type (f (e v)) = t v
    simpa only [Equiv.symm_apply_apply] using ht (e v)
  · intro S hS
    have hh : 2 ≤ (S.image e).card := by rw [card_image_of_injective _ e.injective]; exact hS
    have he := hc (S.image e) hh
    change labels (S.image (fun x => f (e x))) = cells S
    simpa only [image_image, Function.comp_def, Equiv.symm_apply_apply, image_id'] using he

end SingletonTransfer.FacePalette
