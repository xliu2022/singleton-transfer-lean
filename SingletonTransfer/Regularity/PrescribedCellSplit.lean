module

public import SingletonTransfer.Regularity.WeightedCellSplit
public import SingletonTransfer.Regularity.RandomCellSplitEdits
public import SingletonTransfer.Regularity.LabelRebalance

/-!
# Exact prescribed sizes with simultaneous test control

Choose the colour probabilities to be the desired proportions, then rebalance
the random labelling. Each colour has at most one count-tolerance of excess,
so exact prescribed sizes cost no additional integer-rounding term.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

open scoped BigOperators

universe u v

attribute [local instance] Classical.propDecidable

/-- Near-prescribed fibres can be rebalanced with at most one count tolerance
per colour, including colours with target size zero. -/
theorem exists_prescribed_rebalance_of_deviation
    {X : Type u} {C : Type v} [Fintype X] [Fintype C]
    (f : X → C) (n : C → ℕ) (hn : ∑ c, n c = Fintype.card X)
    {η : ℝ} (hη : 0 ≤ η)
    (hdev : ∀ c, |((labelCell f c).card : ℝ) - n c| ≤ η) :
    ∃ g : X → C, (∀ c, (labelCell g c).card = n c) ∧
      ((Finset.univ.filter fun x => g x ≠ f x).card : ℝ) ≤ Fintype.card C * η := by
  obtain ⟨g, hg, hedit⟩ := exists_label_rebalance f n hn
  refine ⟨g, hg, ?_⟩
  have heach (c : C) : (((labelCell f c).card - n c : ℕ) : ℝ) ≤ η := by
    by_cases hle : n c ≤ (labelCell f c).card
    · rw [Nat.cast_sub hle]
      exact (abs_le.mp (hdev c)).2
    · rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt (Nat.lt_of_not_ge hle)), Nat.cast_zero]
      exact hη
  have hsum : ((∑ c, ((labelCell f c).card - n c) : ℕ) : ℝ) ≤
      Fintype.card C * η := by
    rw [Nat.cast_sum]
    calc
      _ ≤ ∑ _c : C, η := Finset.sum_le_sum fun c _ => heach c
      _ = _ := by simp
  exact (Nat.cast_le.mpr hedit).trans hsum

namespace RandomSplit

variable {X : Type u} [DecidableEq X] {q : ℕ}

/-- A source partition with arbitrary exact target sizes controls every test.
The probabilities, and hence the targets, may depend on the actual source.
The concentration budget itself depends only on the number of colours. -/
theorem exists_prescribed_split_test_counts {A : Type v} [Fintype A]
    (E : Finset X) (n : Fin q → ℕ) (hn : ∑ c, n c = E.card)
    (S : A → Finset X) {η : ℝ} (hη : 0 ≤ η)
    (hfailure : E.Nonempty → 2 * (q : ℝ) * (Fintype.card A + 1) *
      Real.exp (-2 * η ^ 2 / E.card) < 1) :
    ∃ χ : E → Fin q,
      (∀ c, (cell E χ c).card = n c) ∧
      (∀ c a, |((cell E χ c ∩ S a).card : ℝ) -
        ((n c : ℝ) / E.card) * (E ∩ S a).card| ≤ ((q : ℝ) + 1) * η) := by
  classical
  by_cases hE : E.Nonempty
  · have hN : (E.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hE.card_pos.ne'
    let w : Fin q → ℝ := fun c => (n c : ℝ) / E.card
    have hw : Palette.IsProbabilityWeight w := by
      refine ⟨fun c => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩
      dsimp only [w]
      rw [← Finset.sum_div, ← Nat.cast_sum, hn, div_self hN]
    obtain ⟨f, hfsize, hftests⟩ :=
      exists_weighted_split_test_counts_and_sizes E hE w hw S hη (hfailure hE)
    have hfdev (c : Fin q) : |((labelCell f c).card : ℝ) - n c| ≤ η := by
      have hc := (hfsize c).le
      dsimp only [w] at hc
      rw [div_mul_cancel₀ _ hN, card_cell_labelCell] at hc
      exact hc
    obtain ⟨g, hg, hedit⟩ := exists_prescribed_rebalance_of_deviation f n
      (by simpa only [Fintype.card_coe] using hn) hη hfdev
    refine ⟨g, fun c => by simpa only [card_cell_labelCell] using hg c, ?_⟩
    intro c a
    have hedit' : ((Finset.univ.filter fun x : E => g x ≠ f x).card : ℝ) ≤
        (q : ℝ) * η := by
      convert hedit using 1
      · congr
      · simp only [Fintype.card_fin]
    have hed : |((cell E g c ∩ S a).card : ℝ) - (cell E f c ∩ S a).card| ≤
        (q : ℝ) * η := (abs_cell_inter_card_sub_le E (S a) g f c).trans
      (by convert hedit' using 1)
    calc
      _ ≤ |((cell E g c ∩ S a).card : ℝ) - (cell E f c ∩ S a).card| +
          |((cell E f c ∩ S a).card : ℝ) - w c * (E ∩ S a).card| := abs_sub_le _ _ _
      _ ≤ (q : ℝ) * η + η := add_le_add hed (hftests c a).le
      _ = _ := by ring
  · have hEempty : E = ∅ := Finset.not_nonempty_iff_eq_empty.mp hE
    obtain ⟨χ, hχ⟩ := exists_label_card (X := E) n
      (by simpa only [Fintype.card_coe] using hn)
    refine ⟨χ, fun c => by simpa only [card_cell_labelCell] using hχ c, ?_⟩
    intro c a
    have hc : cell E χ c = ∅ := Finset.subset_empty.mp (hEempty ▸ cell_subset E χ c)
    simp only [hc, hEempty, Finset.empty_inter, Finset.card_empty, Nat.cast_zero,
      div_zero, zero_mul, sub_self, abs_zero]
    positivity

end RandomSplit
end SingletonTransfer.Regularity
