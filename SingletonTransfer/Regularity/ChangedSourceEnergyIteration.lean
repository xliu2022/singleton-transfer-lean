module

public import SingletonTransfer.Regularity.ChangedSourceFamilyEnergy

/-!
# A telescoping energy ledger for changing actual colour sources

At step `t`, the coarse/fine increment is measured using the old source
`f t`. The next state may use a different source `f (t+1)`. Its actual edit
mass pays for the loss that prevents the raw increments from telescoping.
This yields a finite stable-step criterion even when sources change at every
step. The sequence itself is supplied; no compatible hierarchy iteration is
asserted by these bookkeeping theorems.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.FacePartition

open scoped BigOperators

universe u v w

attribute [local instance] Classical.propDecidable

variable {k : ℕ} {I : Type u} [Fintype I] [LinearOrder I]
  {V : I → Type v} [∀ i, Fintype (V i)]
  {J : Type w} [Fintype J]

/-- The old-source increments telescope after charging the actual change to
the source at the next partition. The partitions need not even refine. -/
theorem sum_familyEnergy_gaps_le_colour_edits
    (P : ℕ → FacePartition k I V)
    (f : ℕ → ∀ e : Face k I, LocalVertices V e.val → J) (n : ℕ) :
    (∑ t ∈ Finset.range n,
      ((P (t + 1)).familyEnergy (fun j e => labelCell (f t e) j) -
        (P t).familyEnergy (fun j e => labelCell (f t e) j))) ≤
      (P n).familyEnergy (fun j e => labelCell (f n e) j) -
        (P 0).familyEnergy (fun j e => labelCell (f 0 e) j) +
          4 * ∑ t ∈ Finset.range n, colourEditMass (f t) (f (t + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have h := (abs_le.mp ((P (n + 1)).abs_familyEnergy_colour_sub_le
      (f n) (f (n + 1)))).2
    linarith

variable [∀ i, Nonempty (V i)]

/-- The sum of all old-source gains is bounded by the actual family-energy
capacity plus the cumulative source-edit charge. -/
theorem sum_familyEnergy_gaps_le_card_add_colour_edits
    (P : ℕ → FacePartition k I V)
    (f : ℕ → ∀ e : Face k I, LocalVertices V e.val → J) (n : ℕ) :
    (∑ t ∈ Finset.range n,
      ((P (t + 1)).familyEnergy (fun j e => labelCell (f t e) j) -
        (P t).familyEnergy (fun j e => labelCell (f t e) j))) ≤
      (Fintype.card J : ℝ) * Fintype.card (Face k I) +
        4 * ∑ t ∈ Finset.range n, colourEditMass (f t) (f (t + 1)) := by
  have h := sum_familyEnergy_gaps_le_colour_edits P f n
  have hcap := (P n).familyEnergy_le_card (fun j e => labelCell (f n e) j)
  have hzero := (P 0).familyEnergy_nonneg (fun j e => labelCell (f 0 e) j)
  linarith

/-- Sufficiently many steps force one small raw gap, provided the cumulative
actual source changes fit the displayed budget. This does not assume that
the old and new source energies coincide. -/
theorem exists_small_familyEnergy_gap_of_colour_edits
    (P : ℕ → FacePartition k I V)
    (f : ℕ → ∀ e : Face k I, LocalVertices V e.val → J)
    (n : ℕ) (ε : ℝ)
    (hbudget : (Fintype.card J : ℝ) * Fintype.card (Face k I) +
      4 * ∑ t ∈ Finset.range n, colourEditMass (f t) (f (t + 1)) < (n : ℝ) * ε) :
    ∃ t < n, (P (t + 1)).familyEnergy (fun j e => labelCell (f t e) j) -
      (P t).familyEnergy (fun j e => labelCell (f t e) j) ≤ ε := by
  by_contra h
  push Not at h
  have hsum : (n : ℝ) * ε ≤ ∑ t ∈ Finset.range n,
      ((P (t + 1)).familyEnergy (fun j e => labelCell (f t e) j) -
        (P t).familyEnergy (fun j e => labelCell (f t e) j)) := by
    calc
      _ = ∑ _t ∈ Finset.range n, ε := by simp
      _ ≤ _ := Finset.sum_le_sum (fun t ht =>
        (h t (Finset.mem_range.mp ht)).le)
  exact (not_lt_of_ge (hsum.trans (sum_familyEnergy_gaps_le_card_add_colour_edits P f n)))
    hbudget

/-- A prescribed sequence of edit budgets can replace the exact measured
edit masses, while retaining the same raw-gap conclusion. -/
theorem exists_small_familyEnergy_gap_of_edit_budgets
    (P : ℕ → FacePartition k I V)
    (f : ℕ → ∀ e : Face k I, LocalVertices V e.val → J)
    (n : ℕ) (ε : ℝ) (η : ℕ → ℝ)
    (hedit : ∀ t < n, colourEditMass (f t) (f (t + 1)) ≤ η t)
    (hbudget : (Fintype.card J : ℝ) * Fintype.card (Face k I) +
      4 * ∑ t ∈ Finset.range n, η t < (n : ℝ) * ε) :
    ∃ t < n, (P (t + 1)).familyEnergy (fun j e => labelCell (f t e) j) -
      (P t).familyEnergy (fun j e => labelCell (f t e) j) ≤ ε := by
  apply exists_small_familyEnergy_gap_of_colour_edits P f n ε
  have hs : (∑ t ∈ Finset.range n, colourEditMass (f t) (f (t + 1))) ≤
      ∑ t ∈ Finset.range n, η t :=
    Finset.sum_le_sum (fun t ht => hedit t (Finset.mem_range.mp ht))
  have hm := mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 4)
  exact lt_of_le_of_lt (add_le_add le_rfl hm) hbudget

end SingletonTransfer.Regularity.FacePartition
