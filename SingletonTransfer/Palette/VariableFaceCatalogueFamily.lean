module

public import SingletonTransfer.Palette.VariableFaceCatalogueRealThreshold
public import SingletonTransfer.Palette.EffectiveCoreAxisRealizations

/-!
# The exhaustive finite list for finitely many prescribed cores

The core identifier and every actual alphabet size are finite data.
Duplicating this list supplies at least two factors, as in the manuscript.
-/

@[expose] public section

namespace SingletonTransfer.VariableFaceCatalogue

open Finset

universe u v

variable {s n T : ℕ} {ι : Type u} [Fintype ι] [DecidableEq ι]
  {B : ι → Type v} [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
  (G : ∀ i, KGraph (s + 1) (B i)) (R : ∀ i, Finset (Face s (B i))) (d : ℚ)

def familyCandidates : Finset (Σ i, Code s n T (B i)) :=
  univ.sigma fun i => candidates (G i) (R i) d

omit [DecidableEq ι] in
@[simp] theorem mem_familyCandidates (i : ι) (p : Code s n T (B i)) :
    (⟨i, p⟩ : Σ i, Code s n T (B i)) ∈ familyCandidates G R d ↔
      RealValid (G i) (R i) (d : ℝ) p := by
  simp only [familyCandidates, mem_sigma, mem_univ, true_and, mem_candidates]

abbrev FamilyMember :=
  {p : Σ i, Code s n T (B i) // p ∈ familyCandidates G R d}

abbrev RepeatedMember := Fin 2 × FamilyMember (n := n) (T := T) G R d

def familyPalette (i : RepeatedMember (n := n) (T := T) G R d) :
    CoreFacePalette s (B i.2.val.1) (Fin n) (Alphabet i.2.val.2.1) :=
  decode (G i.2.val.1) i.2.val.2

omit [DecidableEq ι] in
theorem familyPalette_valid (i : RepeatedMember (n := n) (T := T) G R d) :
    RealValid (G i.2.val.1) (R i.2.val.1) (d : ℝ) i.2.val.2 :=
  (mem_familyCandidates G R d i.2.val.1 i.2.val.2).mp i.2.property

omit [DecidableEq ι] in
theorem familyCandidates_nonempty [Nonempty ι] (hd : d ≤ 1) (hT : T ≤ n)
    (hdegree : (d : ℝ) * n ≤ (n : ℝ) - s) :
    (familyCandidates (n := n) (T := T) G R d).Nonempty := by
  classical
  let i : ι := Classical.choice inferInstance
  obtain ⟨p, hp⟩ := candidates_nonempty (G i) (R i) d hd hT hdegree
  exact ⟨⟨i, p⟩, mem_sigma.mpr ⟨mem_univ i, hp⟩⟩

omit [DecidableEq ι] in
theorem repeatedMember_has_two [Nonempty ι] (hd : d ≤ 1) (hT : T ≤ n)
    (hdegree : (d : ℝ) * n ≤ (n : ℝ) - s) :
    Nonempty (RepeatedMember (n := n) (T := T) G R d) ∧
      2 ≤ Fintype.card (RepeatedMember (n := n) (T := T) G R d) := by
  obtain ⟨p, hp⟩ := familyCandidates_nonempty G R d hd hT hdegree
  let j : FamilyMember (n := n) (T := T) G R d := ⟨p, hp⟩
  refine ⟨⟨(0, j)⟩, ?_⟩
  have hpos : 0 < Fintype.card (FamilyMember (n := n) (T := T) G R d) :=
    Fintype.card_pos_iff.mpr ⟨j⟩
  rw [Fintype.card_prod, Fintype.card_fin]
  omega

end SingletonTransfer.VariableFaceCatalogue
