module

public import SingletonTransfer.Palette.FaceRealizationUniversal

/-! # Universal face assignments on an actual finite ordinal -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.FacePalette

open Finset

universe u v

attribute [local instance] Classical.propDecidable

variable {k : ℕ} {A : Type u} [Fintype A] [DecidableEq A]
  {C : ProperFace k A → Type v} [∀ J, Fintype (C J)] [∀ J, Nonempty (C J)]

theorem exists_universal_ordinal (N : ℕ) :
    ∃ H : ℕ, ∃ type : Fin H → A, ∃ labels : Finset (Fin H) → Profile C,
      Universal N type labels := by
  classical
  obtain ⟨cells, hcells⟩ := exists_universal_labels (C := C) N
  let e := Fintype.equivFin (UniversalVertex (C := C) N)
  refine ⟨Fintype.card (UniversalVertex (C := C) N),
    fun j => universalType N (e.symm j), fun S => cells (S.image e.symm), ?_⟩
  intro b hb type labels
  obtain ⟨f, htype, hlabels⟩ := hcells b hb type labels
  refine ⟨f.trans e.toEmbedding, ?_, ?_⟩
  · intro j
    simpa only [Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
      Equiv.symm_apply_apply] using htype j
  · intro S hS
    have heq : (S.image (f.trans e.toEmbedding)).image e.symm = S.image f := by
      rw [image_image]
      apply image_congr
      intro x _
      exact e.symm_apply_apply (f x)
    change cells ((S.image (f.trans e.toEmbedding)).image e.symm) = labels S
    rw [heq]
    exact hlabels S hS

end SingletonTransfer.FacePalette
