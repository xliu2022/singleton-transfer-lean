module

public import SingletonTransfer.Regularity.EquitableLabels
public import SingletonTransfer.Regularity.RandomCellSplitEdits
public import SingletonTransfer.Regularity.RandomCellSplitRegularity

/-!
# Equitable splitting with simultaneous test control

First colour the actual source independently, then rebalance its fibres to
the quotient-and-remainder targets. The number of changed labels bounds
the additional error on every test. The resulting actual cells are both
equitable and regular at the divided density.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.RandomSplit

universe u v

variable {X : Type u} [DecidableEq X] {q : ℕ}

/-- Random splitting followed by exact rebalancing controls all tests
and attains prescribed equitable fibre sizes. -/
theorem exists_equitable_split_test_counts_and_sizes {A : Type v} [Fintype A]
    (E : Finset X) (hE : E.Nonempty) (hq : 0 < q) (S : A → Finset X)
    {η : ℝ} (hη : 0 ≤ η)
    (hfailure : 2 * (q : ℝ) * (Fintype.card A + 1) *
      Real.exp (-2 * η ^ 2 / E.card) < 1) :
    ∃ χ : E → Fin q,
      (∀ c, (cell E χ c).card = equitableTarget E.card q c) ∧
      (∀ c a, |((cell E χ c ∩ S a).card : ℝ) - (E ∩ S a).card / (q : ℝ)| ≤
        ((q : ℝ) + 1) * η + q) := by
  classical
  obtain ⟨f, hfsize, hftests⟩ := exists_split_test_counts_and_sizes E hE hq S hη hfailure
  have hfdev (c : Fin q) :
      |((labelCell f c).card : ℝ) - (Fintype.card E : ℝ) / q| ≤ η := by
    simpa only [← card_cell_labelCell E f c, Fintype.card_coe] using (hfsize c).le
  obtain ⟨g, hgsize, hchange⟩ := exists_equitable_rebalance_of_deviation hq f hfdev
  refine ⟨g, ?_, ?_⟩
  · intro c
    simpa only [card_cell_labelCell, Fintype.card_coe] using hgsize c
  · intro c a
    have hedit := (abs_cell_inter_card_sub_le E (S a) g f c).trans hchange
    calc
      _ ≤ |((cell E g c ∩ S a).card : ℝ) - (cell E f c ∩ S a).card| +
          |((cell E f c ∩ S a).card : ℝ) - (E ∩ S a).card / (q : ℝ)| :=
        abs_sub_le _ _ _
      _ ≤ (q : ℝ) * (η + 1) + η := add_le_add hedit (hftests c a).le
      _ = _ := by ring

/-- The same construction includes an empty source without imposing a
meaningless concentration condition at zero source size. -/
theorem exists_equitable_split_test_counts {A : Type v} [Fintype A]
    (E : Finset X) (hq : 0 < q) (S : A → Finset X) {η : ℝ} (hη : 0 ≤ η)
    (hfailure : E.Nonempty → 2 * (q : ℝ) * (Fintype.card A + 1) *
      Real.exp (-2 * η ^ 2 / E.card) < 1) :
    ∃ χ : E → Fin q,
      (∀ c, (cell E χ c).card = equitableTarget E.card q c) ∧
      (∀ c a, |((cell E χ c ∩ S a).card : ℝ) - (E ∩ S a).card / (q : ℝ)| ≤
        ((q : ℝ) + 1) * η + q) := by
  classical
  by_cases hE : E.Nonempty
  · exact exists_equitable_split_test_counts_and_sizes E hE hq S hη (hfailure hE)
  · have hEempty : E = ∅ := Finset.not_nonempty_iff_eq_empty.mp hE
    obtain ⟨χ, hχ⟩ := exists_equitable_label (X := E) hq
    refine ⟨χ, ?_, ?_⟩
    · intro c
      simpa only [card_cell_labelCell, Fintype.card_coe] using hχ c
    · intro c a
      have hc : cell E χ c = ∅ :=
        Finset.subset_empty.mp (hEempty ▸ cell_subset E χ c)
      simp only [hc, hEempty, Finset.empty_inter, Finset.card_empty, Nat.cast_zero,
        zero_div, sub_self, abs_zero]
      positivity

/-- A sufficient rounding budget expresses the final test error as a
fraction of the actual ambient size. -/
theorem equitable_count_error_le {η : ℝ} {M : ℕ} (hround : (q : ℝ) ≤ η * M) :
    ((q : ℝ) + 1) * (η * M) + q ≤ ((q : ℝ) + 2) * η * M := by
  nlinarith

omit [DecidableEq X] in
/-- The actual equitable cells are nonempty whenever the source has at
least one point per colour. -/
theorem cells_nonempty_of_equitable_sizes {E : Finset X} (χ : E → Fin q)
    (hq : 0 < q) (hsize : ∀ c, (cell E χ c).card = equitableTarget E.card q c)
    (hcard : q ≤ E.card) (c : Fin q) : (cell E χ c).Nonempty := by
  apply Finset.card_pos.mp
  rw [hsize c]
  exact equitableTarget_pos hq hcard c

/-- Exact equitable cells inherit regularity simultaneously, including
empty sources. The displayed budget accounts for concentration, rounding
and the source's original discrepancy. -/
theorem exists_equitable_split_regularOn {E Ω : Finset X} {test : Finset X → Prop}
    (T : Finset (Finset X)) (hq : 0 < q)
    {d δ θ γ : ℝ} (hE : RegularOn E Ω test d δ)
    (hd : d ∈ Set.Icc 0 1) (hδ : 0 ≤ δ) (hθ : 0 ≤ θ)
    (hΩ : Ω.Nonempty) (hγ : 0 < γ)
    (hround : (q : ℝ) ≤ θ * Ω.card)
    (hbudget : ((q : ℝ) + 2) * θ + δ / q ≤ γ ^ 2)
    (hcover : ∀ B, test B → B ⊆ Ω → B ∈ T)
    (hfailure : E.Nonempty → 2 * (q : ℝ) * (T.card + 1) *
      Real.exp (-2 * (θ * Ω.card) ^ 2 / E.card) < 1) :
    ∃ χ : E → Fin q,
      (∀ c, (cell E χ c).card = equitableTarget E.card q c) ∧
      (∀ c B, B ∈ T →
        |((cell E χ c ∩ B).card : ℝ) - (E ∩ B).card / (q : ℝ)| ≤
          ((q : ℝ) + 2) * θ * Ω.card) ∧
      (∀ c, RegularOn (cell E χ c) Ω test (d / q) γ) := by
  obtain ⟨χ, hsize, htests⟩ := exists_equitable_split_test_counts E hq
    (fun B : T => B.val) (mul_nonneg hθ (Nat.cast_nonneg Ω.card))
    (by simpa only [Fintype.card_coe] using hfailure)
  have hcount (c : Fin q) (B : Finset X) (hB : B ∈ T) :
      |((cell E χ c ∩ B).card : ℝ) - (E ∩ B).card / (q : ℝ)| ≤
        ((q : ℝ) + 2) * θ * Ω.card :=
    (htests c ⟨B, hB⟩).trans (equitable_count_error_le hround)
  refine ⟨χ, hsize, hcount, ?_⟩
  intro c
  exact regularOn_cell χ c hq hE hd hδ hΩ hγ hbudget
    (fun B hB hBΩ => hcount c B (hcover B hB hBΩ))

end SingletonTransfer.Regularity.RandomSplit
