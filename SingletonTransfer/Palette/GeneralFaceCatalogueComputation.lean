module

public import SingletonTransfer.Palette.GeneralFiniteRealization
public import SingletonTransfer.Palette.HigherFaceCloneCatalogue
public import SingletonTransfer.Constructions.EffectiveMixedTree

/-!
# The exact bounded face catalogue and its products as executable data

Membership is decided by the rational marginal solver. The finite list is
duplicated and sorted by natural-number encodings, so its ordinal index
does not use a choice of an enumeration.
-/

@[expose] public section

namespace SingletonTransfer.FaceCatalogue

open Finset

universe u v

variable {s n T : ℕ} {I : Type u} [Fintype I] [DecidableEq I] [Encodable I]
  {B : Type v} [Fintype B] [DecidableEq B] [Encodable B]

instance (E : Face (s + 1) (Fin n)) :
    Encodable (FacePalette.LocalProfile (Alphabet s n T) E) :=
  Encodable.ofEquiv _ (Equiv.piEquivSubtypeSigma (FacePalette.LocalFace E)
    (fun J => Alphabet s n T J.val))

instance : Encodable (FacePalette.Profile (Alphabet s n T)) :=
  Encodable.ofEquiv _ (Equiv.piEquivSubtypeSigma (ProperFace (s + 1) (Fin n))
    (Alphabet s n T))

instance : Encodable (AuxiliaryCode s n T) :=
  Encodable.ofEquiv _ (Equiv.piEquivSubtypeSigma (Face (s + 1) (Fin n))
    (fun E => Finset (FacePalette.LocalProfile (Alphabet s n T) E)))

instance : Encodable (Code s n T B) := by
  unfold Code
  infer_instance

instance : DecidableEq (Code s n T B) := Encodable.decidableEqOfEncodable _

abbrev ComputedFamily (C : I → KGraph (s + 1) B)
    (R : I → Finset (Face s B)) (d : ℚ) :=
  Σ i, candidates (n := n) (T := T) (C i) (R i) d

instance (C : I → KGraph (s + 1) B) (R : I → Finset (Face s B)) (d : ℚ) :
    Encodable (ComputedFamily (n := n) (T := T) C R d) := by
  change Encodable (Σ i, {p : Code s n T B // p ∈ candidates (C i) (R i) d})
  haveI (i : I) : Encodable {p : Code s n T B // p ∈ candidates (C i) (R i) d} := by
    exact @Subtype.encodable (Code s n T B) (fun p => p ∈ candidates (C i) (R i) d)
      inferInstance (fun p => Finset.decidableMem p _)
  infer_instance

def computedFamilyEquiv (C : I → KGraph (s + 1) B)
    (R : I → Finset (Face s B)) (d : ℚ) :
    ComputedFamily (n := n) (T := T) C R d ≃ Family (n := n) (T := T) C R d where
  toFun p := ⟨p.1, p.2.val, (mem_candidates (C p.1) (R p.1) d p.2.val).mp p.2.property⟩
  invFun p := ⟨p.1, p.2.val, (mem_candidates (C p.1) (R p.1) d p.2.val).mpr p.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

abbrev RepeatedComputedFamily (C : I → KGraph (s + 1) B)
    (R : I → Finset (Face s B)) (d : ℚ) :=
  Fin 2 × ComputedFamily (n := n) (T := T) C R d

def computedFamilyOrder (C : I → KGraph (s + 1) B)
    (R : I → Finset (Face s B)) (d : ℚ) : ℕ :=
  Fintype.card (RepeatedComputedFamily (n := n) (T := T) C R d)

def computedFamilyIndex (C : I → KGraph (s + 1) B)
    (R : I → Finset (Face s B)) (d : ℚ)
    (j : Fin (computedFamilyOrder (n := n) (T := T) C R d)) :
    Family (n := n) (T := T) C R d :=
  computedFamilyEquiv C R d
    ((MixedTree.encodedEquivFin (RepeatedComputedFamily (n := n) (T := T) C R d)).symm j).2

omit [DecidableEq I] in
theorem computedFamilyIndex_surjective (C : I → KGraph (s + 1) B)
    (R : I → Finset (Face s B)) (d : ℚ) :
    Function.Surjective (computedFamilyIndex (n := n) (T := T) C R d) := by
  intro p
  refine ⟨MixedTree.encodedEquivFin (RepeatedComputedFamily (n := n) (T := T) C R d)
    (0, (computedFamilyEquiv C R d).symm p), ?_⟩
  simp only [computedFamilyIndex, Equiv.symm_apply_apply, Equiv.apply_symm_apply]

omit [DecidableEq I] [Encodable I] [Encodable B] in
theorem computedFamilyOrder_two_le [Nonempty I]
    (C : I → KGraph (s + 1) B) (R : I → Finset (Face s B)) (d : ℚ)
    (hd : d ≤ 1) (hT : T ≤ n) (hdegree : (d : ℝ) * n ≤ (n : ℝ) - s) :
    2 ≤ computedFamilyOrder (n := n) (T := T) C R d := by
  classical
  let : Nonempty (Family (n := n) (T := T) C R d) := family_nonempty C R d hd hT hdegree
  let : Nonempty (ComputedFamily (n := n) (T := T) C R d) :=
    (computedFamilyEquiv C R d).nonempty
  have hp : 0 < Fintype.card (ComputedFamily (n := n) (T := T) C R d) := Fintype.card_pos
  change 2 ≤ Fintype.card (Fin 2 × ComputedFamily (n := n) (T := T) C R d)
  rw [Fintype.card_prod, Fintype.card_fin]
  omega

def computedRealizationProduct (C : I → KGraph (s + 1) B)
    (R : I → Finset (Face s B)) (d : ℚ) (H : ℕ) (type : Fin H → Fin n)
    (labels : Finset (Fin H) → FacePalette.Profile (Alphabet s n T)) :
    KGraph (s + 1) (Fin (computedFamilyOrder (n := n) (T := T) C R d) → B ⊕ Fin H) :=
  KGraph.finiteProduct (fun j =>
    (decode (C (computedFamilyIndex (n := n) (T := T) C R d j).1)
      (computedFamilyIndex (n := n) (T := T) C R d j).2.val).finiteRealizationGraph type labels)

omit [DecidableEq I] in
theorem computedRealizationProduct_eq_pi
    (C : I → KGraph (s + 1) B) (R : I → Finset (Face s B)) (d : ℚ)
    (H : ℕ) (type : Fin H → Fin n)
    (labels : Finset (Fin H) → FacePalette.Profile (Alphabet s n T))
    [Nonempty (Fin (computedFamilyOrder (n := n) (T := T) C R d))] :
    computedRealizationProduct C R d H type labels =
      KGraph.pi (fun j =>
        (decode (C (computedFamilyIndex (n := n) (T := T) C R d j).1)
          (computedFamilyIndex (n := n) (T := T) C R d j).2.val).realizationGraph type labels) := by
  simp only [computedRealizationProduct, CoreFacePalette.finiteRealizationGraph_eq,
    KGraph.finiteProduct_eq_pi]

def computedRealizationOrder (C : I → KGraph (s + 1) B)
    (R : I → Finset (Face s B)) (d : ℚ) (H : ℕ) : ℕ :=
  Fintype.card (Fin (computedFamilyOrder (n := n) (T := T) C R d) → B ⊕ Fin H)

def computedRealizationGraph (C : I → KGraph (s + 1) B)
    (R : I → Finset (Face s B)) (d : ℚ) (H : ℕ) (type : Fin H → Fin n)
    (labels : Finset (Fin H) → FacePalette.Profile (Alphabet s n T)) :
    KGraph (s + 1) (Fin (computedRealizationOrder (n := n) (T := T) C R d H)) :=
  (computedRealizationProduct C R d H type labels).relabel
    (MixedTree.encodedEquivFin (Fin (computedFamilyOrder (n := n) (T := T) C R d) → B ⊕ Fin H))

end SingletonTransfer.FaceCatalogue
