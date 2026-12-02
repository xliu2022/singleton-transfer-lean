module

public import SingletonTransfer.Palette.HigherFaceWitnesses
public import SingletonTransfer.Hypergraph.FaceSupersets

/-!
# The exact bounded-alphabet theorem for finite face palettes

One witness is kept for every support edge and every admissible `T`-set.
A fixed proper face occurs in precisely the two stated binomial numbers
of potential witnesses. The actual restricted palette preserves both
support and all admissible `T`-sets.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.FacePalette

universe u v

attribute [local instance] Classical.propDecidable

variable {k T : ℕ} {A : Type u} [Fintype A] [DecidableEq A]
  {C : ProperFace k A → Type v} [∀ J, Nonempty (C J)]

def witnessSupersetEmbedding (P : FacePalette k A C) (T : ℕ) (J : ProperFace k A) :
    {w : P.Witness T // J.val ⊆ P.witnessSet T w} ↪
      ({e : Face k A // J.val ⊆ e.val} ⊕ {U : Face T A // J.val ⊆ U.val}) where
  toFun := by
    rintro ⟨w, hw⟩
    cases w with
    | inl e => exact Sum.inl ⟨e.val, hw⟩
    | inr U => exact Sum.inr ⟨U.val, hw⟩
  inj' := by
    intro w z h
    apply Subtype.ext
    cases w with
    | mk w hw =>
      cases z with
      | mk z hz =>
        cases w with
        | inl e =>
          cases z with
          | inl f =>
            change (Sum.inl (⟨e.val, hw⟩ : {e : Face k A // J.val ⊆ e.val}) :
              {e : Face k A // J.val ⊆ e.val} ⊕ {U : Face T A // J.val ⊆ U.val}) =
                Sum.inl ⟨f.val, hz⟩ at h
            have he : e.val = f.val :=
              congrArg (fun z : {e : Face k A // J.val ⊆ e.val} => z.val) (Sum.inl.inj h)
            exact congrArg Sum.inl (Subtype.ext he)
          | inr U => cases h
        | inr U =>
          cases z with
          | inl e => cases h
          | inr V =>
            change (Sum.inr (⟨U.val, hw⟩ : {U : Face T A // J.val ⊆ U.val}) :
              {e : Face k A // J.val ⊆ e.val} ⊕ {U : Face T A // J.val ⊆ U.val}) =
                Sum.inr ⟨V.val, hz⟩ at h
            have hU : U.val = V.val :=
              congrArg (fun z : {U : Face T A // J.val ⊆ U.val} => z.val) (Sum.inr.inj h)
            exact congrArg Sum.inr (Subtype.ext hU)

omit [∀ J, Nonempty (C J)] in
theorem card_witnesses_containing_le (P : FacePalette k A C) (hT : k ≤ T)
    (J : ProperFace k A) :
    Fintype.card {w : P.Witness T // J.val ⊆ P.witnessSet T w} ≤
      (Fintype.card A - J.val.card).choose (k - J.val.card) +
        (Fintype.card A - J.val.card).choose (T - J.val.card) := by
  have h := Fintype.card_le_of_injective (P.witnessSupersetEmbedding T J)
    (P.witnessSupersetEmbedding T J).injective
  rw [Fintype.card_sum, Face.card_supersets J.val k J.property.2.le,
    Face.card_supersets J.val T (J.property.2.le.trans hT)] at h
  exact h

theorem card_prunedAlphabet_le (P : FacePalette k A C) (hT : k ≤ T) (J : ProperFace k A) :
    (P.prunedAlphabet T J).card ≤ max 1
      ((Fintype.card A - J.val.card).choose (k - J.val.card) +
        (Fintype.card A - J.val.card).choose (T - J.val.card)) := by
  have h := WitnessAlphabet.card_retainedSymbols_le
    (fun J w => J.val ⊆ P.witnessSet T w) (P.witnessProfile T) J
  have hc := P.card_witnesses_containing_le hT J
  apply h.trans
  apply max_le_max le_rfl
  convert hc using 1
  exact congrArg (@Fintype.card {w : P.Witness T // J.val ⊆ P.witnessSet T w})
    (Subsingleton.elim _ _)

/-- The retained alphabets are actual nonempty finite subsets of the original
symbols, with the manuscript's exact binomial bounds. -/
theorem bounded_alphabets (P : FacePalette k A C) (hT : k ≤ T) :
    ∃ S : ∀ J, Finset (C J),
      (∀ J, (S J).Nonempty ∧ (S J).card ≤ max 1
        ((Fintype.card A - J.val.card).choose (k - J.val.card) +
          (Fintype.card A - J.val.card).choose (T - J.val.card))) ∧
      (P.restrictAlphabets S).support = P.support ∧
      ∀ U : Face T A, (P.restrictAlphabets S).IsClique U.val ↔ P.IsClique U.val := by
  exact ⟨P.prunedAlphabet T, fun J =>
    ⟨P.prunedAlphabet_nonempty T J, P.card_prunedAlphabet_le hT J⟩,
    P.pruned_support T, P.pruned_clique_iff T⟩

end SingletonTransfer.FacePalette
