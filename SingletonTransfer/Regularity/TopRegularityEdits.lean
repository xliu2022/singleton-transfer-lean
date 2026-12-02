module

public import SingletonTransfer.Regularity.ComplexEditRegularity

/-!
# Top regularity after relative boundary edits

Measuring changes relative to the old actual boundary retains the order of
the regularity parameters. The old top error is never divided by the lower
profile volume. That volume only specifies how small the lower-label edits
must be to meet the relative boundary budget.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

open scoped symmDiff

universe u v

attribute [local instance] Classical.propDecidable

/-- The old top tolerance and relative edit allowance can both be chosen
before any lower-cell density or profile-volume bound is specified. -/
theorem exists_top_edit_tolerances {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ δ β : ℝ, 0 < δ ∧ 0 < β ∧ β < 1 ∧ δ + β ≤ (1 - β) * ε ^ 2 := by
  have hsq : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hsq1 : ε ^ 2 ≤ 1 := by nlinarith
  have hquarter : ε ^ 2 / 4 ≤ (1 / 4 : ℝ) := by linarith
  refine ⟨ε ^ 2 / 4, ε ^ 2 / 4, by positivity, by positivity, by linarith, ?_⟩
  have hprod := mul_le_mul_of_nonneg_right hquarter hsq.le
  nlinarith

/-- Relative boundary and relation edits preserve regularity without
replacing the old boundary volume by the size of the full assignment space. -/
theorem RegularOn.edit_ambient_of_relative_budget
    {X : Type u} [DecidableEq X] {E F Ω Ω' : Finset X}
    {test : Finset X → Prop} {d δ ε β η : ℝ}
    (h : RegularOn E Ω test d δ) (hΩ : Ω.Nonempty)
    (hd : d ∈ Set.Icc (0 : ℝ) 1) (hδ : 0 ≤ δ) (hε : 0 < ε) (hβ : β < 1)
    (hboundary : ((Ω ∆ Ω').card : ℝ) ≤ β * Ω.card)
    (hsource : (((E ∆ F) ∩ Ω').card : ℝ) ≤ η * Ω.card)
    (hinter : ∀ B, test B → test (B ∩ Ω))
    (hbudget : δ + β + η ≤ (1 - β) * ε ^ 2) :
    Ω'.Nonempty ∧ RegularOn F Ω' test d ε := by
  have hcard := (abs_card_sub_card_le_symmDiff Ω Ω').trans hboundary
  have hvolume : (1 - β) * (Ω.card : ℝ) ≤ Ω'.card := by
    have hc := (abs_le.mp hcard).2
    nlinarith
  have hnewpos : (0 : ℝ) < Ω'.card :=
    (mul_pos (sub_pos.mpr hβ) (Nat.cast_pos.mpr hΩ.card_pos)).trans_le hvolume
  have hnew : Ω'.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hnewpos)
  refine ⟨hnew, DiscrepancyOn.regularOn ?_ hnew hε⟩
  intro B hB hBΩ'
  have hnewpoints : ((Ω' \ Ω).card : ℝ) ≤ β * Ω.card := by
    refine le_trans ?_ hboundary
    exact_mod_cast Finset.card_le_card
      (show Ω' \ Ω ⊆ Ω ∆ Ω' from fun x hx =>
        Finset.mem_symmDiff.mpr (Or.inr (Finset.mem_sdiff.mp hx)))
  have hold := (h.discrepancyOn hd hδ).edit_ambient_count (F := F) (d' := d)
    hd hinter hB hBΩ'
  simp only [sub_self, abs_zero, zero_mul, add_zero] at hold
  have htotal := hold.trans (add_le_add (add_le_add le_rfl hnewpoints) hsource)
  have hscale := mul_le_mul_of_nonneg_right hbudget (Nat.cast_nonneg Ω.card)
  have hvol := mul_le_mul_of_nonneg_left hvolume (sq_nonneg ε)
  nlinarith

namespace ComplexPartition

open PartiteComplex

variable {I : Type u} [Fintype I] [LinearOrder I]
  {V : I → Type v} [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
  {s : ℕ} {a : ℕ → ℕ}

/-- Actual lower-label edits preserve top host regularity with a budget
independent of the old lower-profile volume. The host relation stays fixed. -/
theorem regularOn_top_of_label_edits
    (P Q : Labeling V s a) (p : Profile I s a) (X : Finset I) (hX : 2 ≤ X.card)
    (q : ℕ) (E : Finset (LocalVertices V X))
    (η : ↥(completeFaces (I := I) s) → ℝ)
    (hedit : ∀ Y, ((changedLabels (P.label Y) (Q.label Y)).card : ℝ) ≤
      η Y * Fintype.card (LocalVertices V Y.val))
    {d δ ε ρ β : ℝ}
    (h : RegularOn E (lowerDomain (relation P p) X)
      (FacePartition.FaceTest q (⟨X, rfl⟩ : Face X.card I)) d δ)
    (hd : d ∈ Set.Icc (0 : ℝ) 1) (hδ : 0 ≤ δ) (hε : 0 < ε) (hρ : 0 < ρ)
    (hvolume : ρ * (Fintype.card (LocalVertices V X) : ℝ) ≤
      (lowerDomain (relation P p) X).card)
    (hβ0 : 0 ≤ β) (hβ : β < 1) (hsmall : lowerLabelEditSum η X ≤ β * ρ)
    (hbudget : δ + β ≤ (1 - β) * ε ^ 2) :
    (lowerDomain (relation Q p) X).Nonempty ∧
      RegularOn E (lowerDomain (relation Q p) X)
        (FacePartition.FaceTest q (⟨X, rfl⟩ : Face X.card I)) d ε := by
  have hpos : (0 : ℝ) < (lowerDomain (relation P p) X).card :=
    (mul_pos hρ (Nat.cast_pos.mpr Fintype.card_pos)).trans_le hvolume
  have hΩ : (lowerDomain (relation P p) X).Nonempty :=
    Finset.card_pos.mp (Nat.cast_pos.mp hpos)
  have hboundary : ((lowerDomain (relation P p) X ∆
      lowerDomain (relation Q p) X).card : ℝ) ≤
      β * (lowerDomain (relation P p) X).card := by
    calc
      _ ≤ lowerLabelEditSum η X * Fintype.card (LocalVertices V X) :=
        lowerDomain_relation_edit_bound P Q p X η hedit
      _ ≤ (β * ρ) * Fintype.card (LocalVertices V X) :=
        mul_le_mul_of_nonneg_right hsmall (Nat.cast_nonneg _)
      _ = β * (ρ * Fintype.card (LocalVertices V X)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hvolume hβ0
  apply h.edit_ambient_of_relative_budget (F := E) (η := 0) hΩ hd hδ hε hβ hboundary
    (by simp) ?_ (by simpa only [add_zero] using hbudget)
  intro B hB
  exact hB.inter_one (by omega) _ (lowerDomain_isFaceTest P p _ hX (by omega))

/-- With a positive number of tests, the new actual top density stays
within the new tolerance, and recentering costs a factor of two. -/
theorem regularOn_top_of_label_edits_at_density
    (P Q : Labeling V s a) (p : Profile I s a) (X : Finset I) (hX : 2 ≤ X.card)
    (q : ℕ) (hq : 0 < q) (E : Finset (LocalVertices V X))
    (η : ↥(completeFaces (I := I) s) → ℝ)
    (hedit : ∀ Y, ((changedLabels (P.label Y) (Q.label Y)).card : ℝ) ≤
      η Y * Fintype.card (LocalVertices V Y.val))
    {d δ ε ρ β : ℝ}
    (h : RegularOn E (lowerDomain (relation P p) X)
      (FacePartition.FaceTest q (⟨X, rfl⟩ : Face X.card I)) d δ)
    (hd : d ∈ Set.Icc (0 : ℝ) 1) (hδ : 0 ≤ δ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hρ : 0 < ρ)
    (hvolume : ρ * (Fintype.card (LocalVertices V X) : ℝ) ≤
      (lowerDomain (relation P p) X).card)
    (hβ0 : 0 ≤ β) (hβ : β < 1) (hsmall : lowerLabelEditSum η X ≤ β * ρ)
    (hbudget : δ + β ≤ (1 - β) * ε ^ 2) :
    (lowerDomain (relation Q p) X).Nonempty ∧
      |relativeDensity E (lowerDomain (relation Q p) X) - d| ≤ ε ∧
      RegularOn E (lowerDomain (relation Q p) X)
        (FacePartition.FaceTest q (⟨X, rfl⟩ : Face X.card I))
        (relativeDensity E (lowerDomain (relation Q p) X)) (2 * ε) := by
  obtain ⟨hΩ, hnew⟩ := regularOn_top_of_label_edits P Q p X hX q E η hedit h hd hδ hε hρ
    hvolume hβ0 hβ hsmall hbudget
  have htest := lowerDomain_isFaceTest Q p (⟨X, rfl⟩ : Face X.card I) hX hq
  exact ⟨hΩ, hnew.ambient htest hε1, hnew.recenter htest hε.le hε1⟩

end ComplexPartition
end SingletonTransfer.Regularity
