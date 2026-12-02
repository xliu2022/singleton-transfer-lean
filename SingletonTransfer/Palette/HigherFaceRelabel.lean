module

public import SingletonTransfer.Palette.HigherFaceCompleteTuple

/-! # Injective face-alphabet relabeling preserves actual supports and clique marginals -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.FacePalette

open Finset

universe u v w

attribute [local instance] Classical.propDecidable

variable {k T : ℕ} {A : Type u} [Fintype A] [DecidableEq A]
  {C : ProperFace k A → Type v} {D : ProperFace k A → Type w}

def relabel (P : FacePalette k A C) (f : ∀ J, C J ↪ D J) : FacePalette k A D where
  allowed E := (P.allowed E).image (mapLocal (fun J => f J))

@[simp] theorem mem_relabel (P : FacePalette k A C) (f : ∀ J, C J ↪ D J)
    (E : Face k A) (p : LocalProfile D E) :
    p ∈ (P.relabel f).allowed E ↔ ∃ q ∈ P.allowed E, mapLocal (fun J => f J) q = p :=
  mem_image

theorem support_relabel (P : FacePalette k A C) (f : ∀ J, C J ↪ D J) :
    (P.relabel f).support = P.support := by
  have he : (univ.filter fun E : Face k A => ((P.relabel f).allowed E).Nonempty) =
      (univ.filter fun E : Face k A => (P.allowed E).Nonempty) := by
    apply filter_congr
    intro E _
    exact image_nonempty
  exact KGraph.ext (congrArg (fun S : Finset (Face k A) => S.image Subtype.val) he)

theorem IsClique.relabel {P : FacePalette k A C} (f : ∀ J, C J ↪ D J)
    {U : Finset A} (hU : P.IsClique U) : (P.relabel f).IsClique U := by
  obtain ⟨p, hp⟩ := hU
  refine ⟨mapProfile (fun J => f J) p, ?_⟩
  intro E hE
  rw [restrict_mapProfile]
  exact mem_image.mpr ⟨restrict C p E, hp E hE, rfl⟩

variable [∀ J, Nonempty (C J)]

def decodeAlphabet (f : ∀ J, C J ↪ D J) (J : ProperFace k A) : D J → C J :=
  Function.invFun (f J)

omit [Fintype A] [DecidableEq A] in
@[simp] theorem decodeAlphabet_apply (f : ∀ J, C J ↪ D J) (J : ProperFace k A) (x : C J) :
    decodeAlphabet f J (f J x) = x := Function.leftInverse_invFun (f J).injective x

omit [Fintype A] [DecidableEq A] in
theorem decode_local_relabel (f : ∀ J, C J ↪ D J) (E : Face k A)
    (p : LocalProfile C E) :
    mapLocal (decodeAlphabet f) (mapLocal (fun J => f J) p) = p := by
  funext J
  exact decodeAlphabet_apply f J.val (p J)

theorem graphOfProfile_relabel_decodes (P : FacePalette k A C) (f : ∀ J, C J ↪ D J)
    (p : Profile D) :
    ((P.relabel f).graphOfProfile p).edges ⊆ (P.graphOfProfile (mapProfile (decodeAlphabet f) p)).edges := by
  intro E hE
  let e : Face k A := ⟨E, ((P.relabel f).graphOfProfile p).uniform E hE⟩
  have hloc := ((P.relabel f).mem_graphOfProfile p e).mp hE
  obtain ⟨q, hq, heq⟩ := (P.mem_relabel f e _).mp hloc
  apply (P.mem_graphOfProfile _ e).mpr
  rw [restrict_mapProfile, ← heq, decode_local_relabel]
  exact hq

theorem IsClique.of_relabel {P : FacePalette k A C} (f : ∀ J, C J ↪ D J)
    {U : Finset A} (hU : (P.relabel f).IsClique U) : P.IsClique U := by
  obtain ⟨p, hp⟩ := hU
  refine ⟨mapProfile (decodeAlphabet f) p, ?_⟩
  intro E hE
  obtain ⟨q, hq, heq⟩ := (P.mem_relabel f E _).mp (hp E hE)
  rw [restrict_mapProfile, ← heq, decode_local_relabel]
  exact hq

theorem cliqueTuples_relabel (P : FacePalette k A C) (f : ∀ J, C J ↪ D J) :
    (P.relabel f).cliqueTuples T = P.cliqueTuples T := by
  ext t
  rw [mem_cliqueTuples, mem_cliqueTuples]
  exact and_congr_right (fun _ => ⟨IsClique.of_relabel f, fun h => h.relabel f⟩)

theorem UniformCliqueMarginals.relabel {P : FacePalette k A C}
    (hP : P.UniformCliqueMarginals T) (f : ∀ J, C J ↪ D J) :
    (P.relabel f).UniformCliqueMarginals T := by
  obtain ⟨ν, hν, hsupp, hmarg⟩ := hP
  refine ⟨ν, hν, ?_, hmarg⟩
  intro t ht
  rw [cliqueTuples_relabel]
  exact hsupp t ht

end SingletonTransfer.FacePalette
