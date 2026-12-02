module

public import SingletonTransfer.Palette.HigherFaceMaps

/-! # A fixed finite alphabet envelope after actual witness pruning -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.FacePalette

universe u v

variable {k T : ℕ} {A : Type u} [Fintype A] [DecidableEq A]
  {C : ProperFace k A → Type v} [∀ J, Nonempty (C J)]

def alphabetBound (k T n j : ℕ) : ℕ :=
  max 1 ((n - j).choose (k - j) + (n - j).choose (T - j))

abbrev BoundedAlphabet (k T : ℕ) (A : Type u) [Fintype A] (J : ProperFace k A) :=
  Fin (alphabetBound k T (Fintype.card A) J.val.card)

instance {J : ProperFace k A} : Nonempty (BoundedAlphabet k T A J) :=
  ⟨⟨0, Nat.zero_lt_of_lt (lt_of_lt_of_le (by decide : 0 < 1) (le_max_left _ _))⟩⟩

def boundedEmbedding (P : FacePalette k A C) (hT : k ≤ T) (J : ProperFace k A) :
    P.prunedAlphabet T J ↪ BoundedAlphabet k T A J :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    change Fintype.card (P.prunedAlphabet T J) ≤
      Fintype.card (Fin (alphabetBound k T (Fintype.card A) J.val.card))
    rw [Fintype.card_coe, Fintype.card_fin]
    exact P.card_prunedAlphabet_le hT J))

def bounded (P : FacePalette k A C) (hT : k ≤ T) : FacePalette k A (BoundedAlphabet k T A) :=
  (P.pruned T).relabel (P.boundedEmbedding hT)

theorem bounded_support (P : FacePalette k A C) (hT : k ≤ T) :
    (P.bounded hT).support = P.support := by
  rw [bounded, support_relabel, pruned_support]

theorem bounded_cliqueTuples (P : FacePalette k A C) (hT : k ≤ T) :
    (P.bounded hT).cliqueTuples T = P.cliqueTuples T := by
  let instRetained (J : ProperFace k A) : Nonempty (P.prunedAlphabet T J) :=
    (P.prunedAlphabet_nonempty T J).to_subtype
  rw [bounded, cliqueTuples_relabel, cliqueTuples_pruned]

theorem UniformCliqueMarginals.bounded {P : FacePalette k A C}
    (hP : P.UniformCliqueMarginals T) (hT : k ≤ T) : (P.bounded hT).UniformCliqueMarginals T := by
  obtain ⟨ν, hν, hsupp, hmarg⟩ := hP
  refine ⟨ν, hν, ?_, hmarg⟩
  intro t ht
  rw [bounded_cliqueTuples]
  exact hsupp t ht

def boundedMap (P : FacePalette k A C) (hT : k ≤ T) : AlphabetMap (P.bounded hT) P := by
  let instRetained (J : ProperFace k A) : Nonempty (P.prunedAlphabet T J) :=
    (P.prunedAlphabet_nonempty T J).to_subtype
  exact (restrictAlphabetMap P (P.prunedAlphabet T)).comp
    (decodeAlphabetMap (P.pruned T) (P.boundedEmbedding hT))

end SingletonTransfer.FacePalette
