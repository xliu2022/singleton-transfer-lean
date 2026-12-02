module

public import SingletonTransfer.Palette.HigherFaceRelabel
public import SingletonTransfer.Palette.FaceRealization

/-! # Actual palette maps carry every realization back to its original face cells -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.FacePalette

open Finset

universe u v w z

variable {k : ℕ} {A : Type u} [Fintype A] [DecidableEq A]
  {C : ProperFace k A → Type v} {D : ProperFace k A → Type w}

structure AlphabetMap (P : FacePalette k A C) (Q : FacePalette k A D) where
  symbol : ∀ J, C J → D J
  allowed : ∀ E (p : LocalProfile C E), p ∈ P.allowed E → mapLocal symbol p ∈ Q.allowed E

theorem AlphabetMap.graphOfProfile {P : FacePalette k A C} {Q : FacePalette k A D}
    (f : AlphabetMap P Q) (p : Profile C) :
    (P.graphOfProfile p).edges ⊆ (Q.graphOfProfile (mapProfile f.symbol p)).edges := by
  intro E hE
  let e : Face k A := ⟨E, (P.graphOfProfile p).uniform E hE⟩
  apply (Q.mem_graphOfProfile _ e).mpr
  rw [restrict_mapProfile]
  exact f.allowed e _ ((P.mem_graphOfProfile p e).mp hE)

def AlphabetMap.realizationEmbedding {P : FacePalette k A C} {Q : FacePalette k A D}
    (f : AlphabetMap P Q) {U : Type z} [Fintype U] [DecidableEq U]
    (type : U → A) (labels : Finset U → Profile C) :
    KGraph.Embedding (P.realizationGraph type labels)
      (Q.realizationGraph type (fun S => mapProfile f.symbol (labels S))) where
  toFun := id
  injective := Function.injective_id
  map_edge := by
    intro E hE
    rw [image_id]
    obtain ⟨hc, p, hp, hprofile⟩ := (P.mem_realizationGraph type labels E).mp hE
    apply (Q.mem_realizationGraph _ _ _).mpr
    refine ⟨hc, mapProfile f.symbol p, f.graphOfProfile p hp, ?_⟩
    intro J S hS htype
    exact congrArg (f.symbol J) (hprofile J S hS htype)

def restrictAlphabetMap (P : FacePalette k A C) (S : ∀ J, Finset (C J)) :
    AlphabetMap (P.restrictAlphabets S) P where
  symbol _ := Subtype.val
  allowed E p hp := (P.mem_restrictAlphabets S E p).mp hp

def decodeAlphabetMap [∀ J, Nonempty (C J)] (P : FacePalette k A C) (f : ∀ J, C J ↪ D J) :
    AlphabetMap (P.relabel f) P where
  symbol := decodeAlphabet f
  allowed := by
    intro E p hp
    obtain ⟨q, hq, he⟩ := (P.mem_relabel f E p).mp hp
    rw [← he, decode_local_relabel]
    exact hq

def AlphabetMap.comp {E : ProperFace k A → Type z}
    {P : FacePalette k A C} {Q : FacePalette k A D} {S : FacePalette k A E}
    (g : AlphabetMap Q S) (f : AlphabetMap P Q) : AlphabetMap P S where
  symbol J := g.symbol J ∘ f.symbol J
  allowed U p hp := g.allowed U _ (f.allowed U p hp)

end SingletonTransfer.FacePalette
