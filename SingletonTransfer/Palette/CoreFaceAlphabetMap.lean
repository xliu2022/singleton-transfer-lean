module

public import SingletonTransfer.Palette.HigherFaceMaps
public import SingletonTransfer.Palette.CoreFaceRealization

/-! # Symbol decoding preserves full realizations and fixes the prescribed core -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.CoreFacePalette

open Finset

universe u v w z y

variable {s : ℕ} {B : Type u} {A : Type v} {U : Type w}
  [Fintype B] [DecidableEq B] [Fintype A] [DecidableEq A]
  [Fintype U] [DecidableEq U]
  {C : ProperFace (s + 1) A → Type z} {D : ProperFace (s + 1) A → Type y}

def replaceAux (P : CoreFacePalette s B A C) (Q : FacePalette (s + 1) A D) :
    CoreFacePalette s B A D where
  aux := Q
  core := P.core
  links := P.links

def alphabetMapRealizationEmbedding (P : CoreFacePalette s B A C)
    (Q : FacePalette (s + 1) A D) (f : FacePalette.AlphabetMap Q P.aux)
    (type : U → A) (labels : Finset U → FacePalette.Profile D) :
    KGraph.Embedding ((P.replaceAux Q).realizationGraph type labels)
      (P.realizationGraph type (fun S => FacePalette.mapProfile f.symbol (labels S))) where
  toFun := id
  injective := Function.injective_id
  map_edge := by
    intro E hE
    rw [image_id]
    rcases ((P.replaceAux Q).mem_realizationGraph type labels E).mp hE with
      ⟨S, hS, rfl⟩ | ⟨S, hS, rfl⟩ | ⟨S, u, hu, rfl⟩
    · exact (P.mem_realizationGraph _ _ _).mpr (Or.inl ⟨S, hS, rfl⟩)
    · apply (P.mem_realizationGraph _ _ _).mpr
      right; left
      refine ⟨S, ?_, rfl⟩
      have h := (f.realizationEmbedding type labels).map_edge S hS
      change S.image id ∈ (P.aux.realizationGraph type
        (fun S => FacePalette.mapProfile f.symbol (labels S))).edges at h
      simpa only [image_id] using h
    · exact (P.mem_realizationGraph _ _ _).mpr (Or.inr (Or.inr ⟨S, u, hu, rfl⟩))

@[simp] theorem alphabetMapRealizationEmbedding_apply (P : CoreFacePalette s B A C)
    (Q : FacePalette (s + 1) A D) (f : FacePalette.AlphabetMap Q P.aux)
    (type : U → A) (labels : Finset U → FacePalette.Profile D) (x : B ⊕ U) :
    P.alphabetMapRealizationEmbedding Q f type labels x = x := rfl

end SingletonTransfer.CoreFacePalette
