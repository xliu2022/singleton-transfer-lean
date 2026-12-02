module

public import SingletonTransfer.Palette.FaceUniversalOrdinal
public import SingletonTransfer.Constructions.EffectiveMixedTree

/-!
# Ordinary executable universal face assignments

Every finite pattern receives its own block. A face contained in one block
reads that block's prescribed label; all remaining faces receive a fixed
computable default. No search or choice of a witness enters these data.
-/

@[expose] public section

namespace SingletonTransfer.FacePalette

open Finset

universe u v

variable {k : ℕ} {A : Type u} [Fintype A] [DecidableEq A] [Encodable A]
  {C : ProperFace k A → Type v} [∀ J, Fintype (C J)]
  [∀ J, DecidableEq (C J)] [∀ J, Encodable (C J)]

local instance : Encodable (Profile C) :=
  Encodable.ofEquiv _ (Equiv.piEquivSubtypeSigma (ProperFace k A) C)

local instance (N : ℕ) : DecidableEq (FinitePattern (C := C) N) :=
  Encodable.decidableEqOfEncodable _

local instance (N : ℕ) : DecidableEq (UniversalVertex (C := C) N) :=
  Encodable.decidableEqOfEncodable _

local instance (N : ℕ) : LinearOrder (UniversalVertex (C := C) N) :=
  LinearOrder.lift' Encodable.encode Encodable.encode_injective

def finiteBlockPull {N : ℕ} (p : FinitePattern (C := C) N)
    (S : Finset (UniversalVertex (C := C) N)) : Finset (Fin p.1.val) :=
  univ.filter fun x => (⟨p, x⟩ : UniversalVertex (C := C) N) ∈ S

omit [∀ J, Fintype (C J)] [∀ J, DecidableEq (C J)] in
theorem finiteBlockPull_eq {N : ℕ} (p : FinitePattern (C := C) N)
    (S : Finset (UniversalVertex (C := C) N)) : finiteBlockPull p S = blockPull p S := by
  ext x
  simp only [finiteBlockPull, blockPull, mem_filter, mem_univ, true_and, mem_preimage,
    blockEmbedding]
  rfl

def defaultProfile [∀ J, Nonempty (C J)] : Profile C := fun J =>
  letI : LinearOrder (C J) := LinearOrder.lift' Encodable.encode Encodable.encode_injective
  (univ : Finset (C J)).min' univ_nonempty

def effectiveUniversalLabels (default : Profile C) (N : ℕ)
    (S : Finset (UniversalVertex (C := C) N)) : Profile C :=
  if hS : S.Nonempty then
    let v := S.min' hS
    if ∀ x ∈ S, x.1 = v.1 then v.1.2.2 (finiteBlockPull v.1 S) else default
  else default

omit [∀ J, DecidableEq (C J)] in
theorem effectiveUniversalLabels_spec (default : Profile C) (N : ℕ) :
    Universal N (universalType N) (effectiveUniversalLabels default N) := by
  intro b hb t cells
  let p : FinitePattern (C := C) N := ⟨⟨b, by omega⟩, t, cells⟩
  refine ⟨blockEmbedding p, fun _ => rfl, ?_⟩
  intro S hS
  let S' := S.image (blockEmbedding p)
  have hS' : S'.Nonempty :=
    (card_pos.mp (by omega : 0 < S.card)).image _
  let v := S'.min' hS'
  have hv : v ∈ S' := min'_mem _ _
  have hvp : v.1 = p := by
    obtain ⟨x, _, hx⟩ := mem_image.mp hv
    exact (congrArg Sigma.fst hx).symm
  have hblock : ∀ x ∈ S', x.1 = v.1 := by
    intro x hx
    obtain ⟨j, _, rfl⟩ := mem_image.mp hx
    exact hvp.symm
  change effectiveUniversalLabels default N S' = cells S
  rw [effectiveUniversalLabels, dite_eq_left hS', ite_eq_left hblock]
  change v.1.2.2 (finiteBlockPull v.1 S') = cells S
  rw [hvp, finiteBlockPull_eq]
  change cells (blockPull p (S.image (blockEmbedding p))) = cells S
  have he : blockPull p (S.image (blockEmbedding p)) = S := by
    ext x
    simp only [blockPull, mem_preimage, mem_image]
    constructor
    · rintro ⟨y, hy, hyx⟩
      exact (blockEmbedding p).injective hyx ▸ hy
    · intro hx
      exact ⟨x, hx, rfl⟩
  rw [he]

def effectiveUniversalOrder (N : ℕ) : ℕ := Fintype.card (UniversalVertex (C := C) N)

def effectiveUniversalType (N : ℕ) : Fin (effectiveUniversalOrder (C := C) N) → A :=
  fun j => universalType N ((MixedTree.encodedEquivFin (UniversalVertex (C := C) N)).symm j)

def effectiveUniversalCells (default : Profile C) (N : ℕ)
    (S : Finset (Fin (effectiveUniversalOrder (C := C) N))) : Profile C :=
  effectiveUniversalLabels default N
    (S.image (MixedTree.encodedEquivFin (UniversalVertex (C := C) N)).symm)

omit [∀ J, DecidableEq (C J)] in
/-- Executable types and cells on a concrete finite ordinal satisfy the
full universal property for every assignment to actual faces. -/
theorem effectiveUniversalCells_spec (default : Profile C) (N : ℕ) :
    Universal N (effectiveUniversalType (C := C) N) (effectiveUniversalCells default N) := by
  let e := MixedTree.encodedEquivFin (UniversalVertex (C := C) N)
  intro b hb t cells
  obtain ⟨f, ht, hc⟩ := effectiveUniversalLabels_spec default N b hb t cells
  refine ⟨f.trans e.toEmbedding, ?_, ?_⟩
  · intro j
    change universalType N (e.symm (e (f j))) = t j
    rw [e.symm_apply_apply]
    exact ht j
  · intro S hS
    have he : (S.image (f.trans e.toEmbedding)).image e.symm = S.image f := by
      rw [image_image]
      apply image_congr
      intro x _
      exact e.symm_apply_apply (f x)
    change effectiveUniversalLabels default N ((S.image (f.trans e.toEmbedding)).image e.symm) = cells S
    rw [he]
    exact hc S hS

end SingletonTransfer.FacePalette
