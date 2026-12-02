module

public import SingletonTransfer.Palette.HigherFaceRestriction
public import SingletonTransfer.Constructions.WitnessAlphabetPruning

/-! # Actual support and clique witnesses for bounded face alphabets -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.FacePalette

universe u v

attribute [local instance] Classical.propDecidable

variable {k : ℕ} {A : Type u} [Fintype A] [DecidableEq A]
  {C : ProperFace k A → Type v} [∀ J, Nonempty (C J)]

abbrev Witness (P : FacePalette k A C) (T : ℕ) :=
  {e : Face k A // (P.allowed e).Nonempty} ⊕ {U : Face T A // P.IsClique U.val}

def witnessSet (P : FacePalette k A C) (T : ℕ) : P.Witness T → Finset A :=
  Sum.elim (fun e => e.val.val) (fun U => U.val.val)

omit [Fintype A] [DecidableEq A] in
theorem witness_isClique (P : FacePalette k A C) (T : ℕ) (w : P.Witness T) :
    P.IsClique (P.witnessSet T w) := by
  cases w with
  | inl e => exact (support_iff_clique P e.val).mp e.property
  | inr U => exact U.property

def witnessProfile (P : FacePalette k A C) (T : ℕ) (w : P.Witness T) : Profile C :=
  (P.witness_isClique T w).choose

omit [Fintype A] [DecidableEq A] in
theorem witnessProfile_allowed (P : FacePalette k A C) (T : ℕ) (w : P.Witness T)
    (e : Face k A) (he : e.val ⊆ P.witnessSet T w) :
    restrict C (P.witnessProfile T w) e ∈ P.allowed e :=
  (P.witness_isClique T w).choose_spec e he

def prunedAlphabet (P : FacePalette k A C) (T : ℕ) (J : ProperFace k A) : Finset (C J) :=
  WitnessAlphabet.retainedSymbols (fun J w => J.val ⊆ P.witnessSet T w) (P.witnessProfile T) J

omit [DecidableEq A] in
theorem prunedAlphabet_nonempty (P : FacePalette k A C) (T : ℕ) (J : ProperFace k A) :
    (P.prunedAlphabet T J).Nonempty :=
  WitnessAlphabet.retainedSymbols_nonempty _ _ J

omit [DecidableEq A] in
theorem witness_mem_prunedAlphabet (P : FacePalette k A C) (T : ℕ)
    (w : P.Witness T) (J : ProperFace k A) (hJ : J.val ⊆ P.witnessSet T w) :
    P.witnessProfile T w J ∈ P.prunedAlphabet T J :=
  WitnessAlphabet.mem_retainedSymbols _ _ J w hJ

def pruned (P : FacePalette k A C) (T : ℕ) :
    FacePalette k A (fun J => P.prunedAlphabet T J) :=
  P.restrictAlphabets (P.prunedAlphabet T)

theorem witness_pruned_isClique (P : FacePalette k A C) (T : ℕ) (w : P.Witness T) :
    (P.pruned T).IsClique (P.witnessSet T w) :=
  IsClique.restrictAlphabets_of_witness (P.prunedAlphabet T) (P.prunedAlphabet_nonempty T)
    (P.witnessProfile T w) (P.witnessProfile_allowed T w) (P.witness_mem_prunedAlphabet T w)

theorem pruned_clique_iff (P : FacePalette k A C) (T : ℕ) (U : Face T A) :
    (P.pruned T).IsClique U.val ↔ P.IsClique U.val := by
  constructor
  · exact IsClique.of_restrictAlphabets
  · intro hU
    exact P.witness_pruned_isClique T (Sum.inr ⟨U, hU⟩)

theorem pruned_allowed_nonempty_iff (P : FacePalette k A C) (T : ℕ) (e : Face k A) :
    ((P.pruned T).allowed e).Nonempty ↔ (P.allowed e).Nonempty := by
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨mapLocal (fun _ => Subtype.val) p, (mem_restrictAlphabets P _ e p).mp hp⟩
  · intro he
    exact (P.witness_pruned_isClique T (Sum.inl ⟨e, he⟩)).support e (Finset.Subset.refl _)

theorem pruned_support (P : FacePalette k A C) (T : ℕ) : (P.pruned T).support = P.support := by
  have hfaces : (Finset.univ.filter fun e : Face k A => ((P.pruned T).allowed e).Nonempty) =
      (Finset.univ.filter fun e : Face k A => (P.allowed e).Nonempty) := by
    apply Finset.filter_congr
    intro e _
    exact P.pruned_allowed_nonempty_iff T e
  exact KGraph.ext (congrArg (fun S : Finset (Face k A) => S.image Subtype.val) hfaces)

end SingletonTransfer.FacePalette
