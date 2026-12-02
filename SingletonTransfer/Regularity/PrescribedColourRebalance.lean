module

public import SingletonTransfer.Regularity.ColourApproximationRegularity

/-!
# Rebalancing named colours with simultaneous test control

The old and new labels use the same alphabet.  First choose an integer
transport whose off-diagonal mass is at most the total excess over the
prescribed sizes.  Then realise exactly that transport by splitting each
old colour with simultaneous test-count control.  The random splitting
error affects the test estimates only; it does not increase the number
of changed labels.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

open scoped BigOperators

universe u v

attribute [local instance] Classical.propDecidable

variable {X : Type u} [Fintype X] [DecidableEq X] {c : ℕ}

/-- With the names of the colours fixed, the number of changed labels is
exactly the off-diagonal mass of the old/new intersection matrix. -/
theorem card_changedLabels_eq_off_diagonal (f g : X → Fin c) :
    (changedLabels f g).card =
      ∑ i, ∑ j, if j ≠ i then (labelCell f i ∩ labelCell g j).card else 0 := by
  exact card_changedLabels_decode_eq f g id

/-- Prescribed sizes admit an integer transport that retains the colour
names and pays only the total excess for its off-diagonal mass. -/
theorem exists_colour_rebalance_transport (f : X → Fin c) (n : Fin c → ℕ)
    (hn : ∑ j, n j = Fintype.card X) :
    ∃ w : Fin c → Fin c → ℕ,
      (∀ i, ∑ j, w i j = (labelCell f i).card) ∧
      (∀ j, ∑ i, w i j = n j) ∧
      (∑ i, ∑ j, if j ≠ i then w i j else 0) ≤
        ∑ i, ((labelCell f i).card - n i) := by
  classical
  obtain ⟨g, hsize, hedit⟩ := exists_label_rebalance f n hn
  let w (i j : Fin c) := (labelCell f i ∩ labelCell g j).card
  refine ⟨w, ?_, ?_, ?_⟩
  · intro i
    exact sum_card_inter_labelCell (labelCell f i) g
  · intro j
    simpa only [w, Finset.inter_comm] using
      (sum_card_inter_labelCell (labelCell g j) f).trans (hsize j)
  · change (∑ i, ∑ j, if j ≠ i then
        (labelCell f i ∩ labelCell g j).card else 0) ≤ _
    rw [← card_changedLabels_eq_off_diagonal, changedLabels_comm]
    exact hedit

/-- Randomly realise a near-diagonal transport without changing any of
its integer entries.  Consequently the simultaneous test-count tolerance
does not appear in the bound for the number of changed labels.  Empty old
fibres require no concentration assumption. -/
theorem exists_prescribed_colour_rebalance_test_counts {A : Type v} [Fintype A]
    (f : X → Fin c) (n : Fin c → ℕ)
    (hn : ∑ j, n j = Fintype.card X)
    (S : A → Finset X) {η : ℝ} (hη : 0 ≤ η)
    (hfailure : ∀ i, (labelCell f i).Nonempty →
      2 * (c : ℝ) * (Fintype.card A + 1) *
        Real.exp (-2 * η ^ 2 / (labelCell f i).card) < 1) :
    ∃ (w : Fin c → Fin c → ℕ) (g : X → Fin c),
      (∀ i, ∑ j, w i j = (labelCell f i).card) ∧
      (∀ j, ∑ i, w i j = n j) ∧
      (∀ i j, (labelCell f i ∩ labelCell g j).card = w i j) ∧
      (∀ j, (labelCell g j).card = n j) ∧
      (changedLabels f g).card ≤ ∑ i, ((labelCell f i).card - n i) ∧
      (∀ j a, |((labelCell g j ∩ S a).card : ℝ) -
        ∑ i, ((w i j : ℝ) / (labelCell f i).card) *
          (labelCell f i ∩ S a).card| ≤ (c : ℝ) * ((c : ℝ) + 1) * η) := by
  classical
  obtain ⟨w, hrow, hcol, hbad⟩ := exists_colour_rebalance_transport f n hn
  have hex (i : Fin c) := RandomSplit.exists_prescribed_split_test_counts
    (labelCell f i) (w i) (hrow i) S hη (hfailure i)
  choose χ hχsize hχtest using hex
  let g := glueFiberLabels f χ
  have hmatrix (i j : Fin c) :
      (labelCell f i ∩ labelCell g j).card = w i j := by
    rw [inter_labelCell_glueFiberLabels]
    exact hχsize i j
  refine ⟨w, g, hrow, hcol, hmatrix, ?_, ?_, ?_⟩
  · intro j
    rw [card_labelCell_glueFiberLabels]
    simpa only [hχsize] using hcol j
  · rw [card_changedLabels_eq_off_diagonal]
    simpa only [hmatrix] using hbad
  · intro j a
    rw [card_labelCell_glueFiberLabels_inter, Nat.cast_sum, ← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ i, |((RandomSplit.cell (labelCell f i) (χ i) j ∩ S a).card : ℝ) -
          ((w i j : ℝ) / (labelCell f i).card) *
            (labelCell f i ∩ S a).card| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin c, ((c : ℝ) + 1) * η :=
        Finset.sum_le_sum fun i _ => hχtest i j a
      _ = (c : ℝ) * ((c : ℝ) + 1) * η := by simp [mul_assoc]

namespace RandomSplit

omit [Fintype X] in
/-- Regular named colours can be rebalanced to arbitrary exact integer
targets while retaining simultaneous discrepancy control at their new
actual densities.  Both errors are normalised by the actual ambient set:
the test error is `c * (c + 1) * θ + c * δ`, whereas the label edit count
is bounded solely by the original size excess. -/
theorem exists_prescribed_colour_rebalance_discrepancy
    (Ω : Finset X) (f : Ω → Fin c) (n : Fin c → ℕ)
    (hn : ∑ j, n j = Ω.card)
    {test : Finset X → Prop} (T : Finset (Finset X))
    (hcover : ∀ B, test B → B ⊆ Ω → B ∈ T)
    {θ δ : ℝ} (hθ : 0 ≤ θ) (hδ : 0 ≤ δ)
    (hreg : ∀ i,
      RegularOn (cell Ω f i) Ω test (relativeDensity (cell Ω f i) Ω) δ)
    (hfailure : ∀ i, (labelCell f i).Nonempty →
      2 * (c : ℝ) * (T.card + 1) *
        Real.exp (-2 * (θ * Ω.card) ^ 2 / (labelCell f i).card) < 1) :
    ∃ g : Ω → Fin c,
      (∀ j, (cell Ω g j).card = n j) ∧
      (changedLabels f g).card ≤ ∑ i, ((cell Ω f i).card - n i) ∧
      (∀ j, DiscrepancyOn (cell Ω g j) Ω test ((n j : ℝ) / Ω.card)
        ((c : ℝ) * ((c : ℝ) + 1) * θ + (c : ℝ) * δ)) := by
  classical
  obtain ⟨w, g, hrow, hcol, _hmatrix, hsize, hedit, hcounts⟩ :=
    exists_prescribed_colour_rebalance_test_counts f n
      (by simpa only [Fintype.card_coe] using hn)
      (fun B : T => restrictedTest Ω B.val)
      (mul_nonneg hθ (Nat.cast_nonneg _))
      (by intro i hi; simpa only [Fintype.card_coe] using hfailure i hi)
  have hnewsize (j : Fin c) : (cell Ω g j).card = n j := by
    rw [card_cell_labelCell]
    exact hsize j
  refine ⟨g, hnewsize, ?_, ?_⟩
  · simpa only [card_cell_labelCell] using hedit
  · intro j
    have hm (i : Fin c) : w i j ≤ (cell Ω f i).card := by
      rw [card_cell_labelCell, ← hrow i]
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    exact discrepancyOn_of_packed_counts (fun i => cell Ω f i)
      (fun i => w i j) (fun i => cell_subset Ω f i) hm (hcol j) hδ
      (fun i => (hreg i).discrepancyOn
        ⟨relativeDensity_nonneg _ _, relativeDensity_le_one _ _⟩ hδ)
      (ξ := (c : ℝ) * ((c : ℝ) + 1) * θ) (F := cell Ω g j)
      (by
        intro B hB hBΩ
        have hb := hcounts j ⟨B, hcover B hB hBΩ⟩
        simpa only [← card_cell_inter_labelCell, ← card_cell_labelCell, mul_assoc] using hb)

end RandomSplit

end SingletonTransfer.Regularity
