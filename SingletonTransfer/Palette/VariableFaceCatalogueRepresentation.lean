module

public import SingletonTransfer.Palette.VariableFaceCatalogue

/-! # Exact alphabet-bijection representation and retained-index decoding -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.VariableFaceCatalogue

open Finset

universe u v

attribute [local instance] Classical.propDecidable

variable {s n T : ℕ} {B : Type u} [Fintype B] [DecidableEq B]
  {C : ProperFace (s + 1) (Fin n) → Type v}
  [∀ J, Fintype (C J)] [∀ J, Nonempty (C J)]

omit [Fintype B] [DecidableEq B] in
/-- Every palette satisfying the exact alphabet bounds occurs in the list
up to an actual bijection on each alphabet, with all core links unchanged. -/
theorem exists_exact_representation
    (G : KGraph (s + 1) B) (R : Finset (Face s B)) (d : ℝ)
    (P : FacePalette (s + 1) (Fin n) C) (links : Face s B → Finset (Fin n))
    (hcard : ∀ J, Fintype.card (C J) ≤ FacePalette.alphabetBound (s + 1) T n J.val.card)
    (hdegree : P.support.HasMinCodegree (d * n))
    (hcliques : P.UniformCliqueMarginals T)
    (hlinks : ∀ U ∈ R, d * n ≤ ((links U).card : ℝ))
    (houtside : ∀ U, U ∉ R → links U = ∅) :
    ∃ p : RealMember (n := n) (T := T) G R d,
      ∃ e : ∀ J, C J ≃ Alphabet p.val.1 J,
        (decode G p.val).aux = P.relabel (fun J => (e J).toEmbedding) ∧
        (decode G p.val).links = links := by
  let sizes : Sizes s n T :=
    ⟨fun J => ⟨Fintype.card (C J), Nat.lt_succ_iff.mpr (hcard J)⟩,
      fun _ => Fintype.card_pos⟩
  let e (J : ProperFace (s + 1) (Fin n)) : C J ≃ Alphabet sizes J := Fintype.equivFin _
  let p : Code s n T B := ⟨sizes, (P.relabel (fun J => (e J).toEmbedding)).allowed, links⟩
  have haux : (decode G p).aux = P.relabel (fun J => (e J).toEmbedding) := rfl
  have hvalid : RealValid G R d p := by
    refine ⟨?_, ?_, hlinks, houtside⟩
    · rw [haux, FacePalette.support_relabel]
      exact hdegree
    · rw [haux]
      exact hcliques.relabel (fun J => (e J).toEmbedding)
  exact ⟨⟨p, hvalid⟩, e, rfl, rfl⟩

omit [Fintype B] [DecidableEq B] in
/-- Witness pruning is represented with its exact retained cardinalities,
and the map back to the original cells retains every selected index. -/
theorem exists_bounded_catalogue_representation
    (G : KGraph (s + 1) B) (R : Finset (Face s B)) (d : ℝ)
    (P : FacePalette (s + 1) (Fin n) C) (links : Face s B → Finset (Fin n))
    (hn : 0 < n) (hT : s + 1 ≤ T)
    (hdegree : P.HasMinAverageCodegree (fun J => Reduced.Sampling.uniformWeight (C J)) d)
    (hcliques : P.UniformCliqueMarginals T)
    (hlinks : ∀ U ∈ R, d * n ≤ ((links U).card : ℝ))
    (houtside : ∀ U, U ∉ R → links U = ∅) :
    ∃ p : RealMember (n := n) (T := T) G R d,
      Nonempty (FacePalette.AlphabetMap (decode G p.val).aux P) ∧
      (decode G p.val).links = links := by
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let instRetained (J : ProperFace (s + 1) (Fin n)) : Nonempty (P.prunedAlphabet T J) :=
    (P.prunedAlphabet_nonempty T J).to_subtype
  have hcard (J : ProperFace (s + 1) (Fin n)) :
      Fintype.card (P.prunedAlphabet T J) ≤ FacePalette.alphabetBound (s + 1) T n J.val.card := by
    simpa only [Fintype.card_coe, Fintype.card_fin, FacePalette.alphabetBound] using
      P.card_prunedAlphabet_le hT J
  have hsupport : (P.pruned T).support.HasMinCodegree (d * n) := by
    rw [P.pruned_support T]
    simpa only [Fintype.card_fin] using
      hdegree.support (fun _ => Reduced.Sampling.isProbabilityWeight_uniformWeight)
  obtain ⟨p, e, haux, hplink⟩ := exists_exact_representation G R d
    (P.pruned T) links hcard hsupport hcliques.pruned hlinks houtside
  refine ⟨p, ?_, hplink⟩
  rw [haux]
  exact ⟨(FacePalette.restrictAlphabetMap P (P.prunedAlphabet T)).comp
    (FacePalette.decodeAlphabetMap (P.pruned T) (fun J => (e J).toEmbedding))⟩

end SingletonTransfer.VariableFaceCatalogue
