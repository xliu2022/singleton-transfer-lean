module

public import SingletonTransfer.Regularity.PrescribedLabels

/-!
# Actual mass of small labelled cells

The assignments in cells of size at most a threshold are counted through
their disjoint label fibres. Their total mass is at most the number of
labels times the threshold. A lower bound on a coarse ambient set converts
this global count into a relative budget on that ambient set.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

open scoped BigOperators

universe u v

attribute [local instance] Classical.propDecidable

variable {X : Type u} {B : Type v} [Fintype X] [Fintype B]

/-- Actual assignments whose labelled cell has size at most `τ`.
Unused labels contribute no assignments, even when `τ = 0`. -/
def smallCellAssignments (b : X → B) (τ : ℝ) : Finset X :=
  Finset.univ.filter fun x => ((labelCell b (b x)).card : ℝ) ≤ τ

/-- The total number of assignments in small cells is bounded by the
number of labels times the threshold, with empty cells included. -/
theorem card_smallCellAssignments_le (b : X → B) {τ : ℝ} (hτ : 0 ≤ τ) :
    ((smallCellAssignments b τ).card : ℝ) ≤ Fintype.card B * τ := by
  classical
  let S : Finset B := Finset.univ.filter fun j => ((labelCell b j).card : ℝ) ≤ τ
  have hcard : (smallCellAssignments b τ).card =
      ∑ j ∈ S, (labelCell b j).card := by
    have hfilter : (Finset.univ.filter fun x : X => b x ∈ S) =
        smallCellAssignments b τ := by
      ext x
      simp only [smallCellAssignments, S, Finset.mem_filter, Finset.mem_univ, true_and]
    symm
    simpa only [labelCell, hfilter] using
      Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset X) S b
  have hcardR : ((smallCellAssignments b τ).card : ℝ) =
      ∑ j ∈ S, ((labelCell b j).card : ℝ) := by exact_mod_cast hcard
  calc
    _ = ∑ j ∈ S, ((labelCell b j).card : ℝ) := hcardR
    _ ≤ ∑ _j ∈ S, τ := Finset.sum_le_sum fun j hj => (Finset.mem_filter.mp hj).2
    _ = (S.card : ℝ) * τ := by simp
    _ ≤ Fintype.card B * τ :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_univ S)) hτ

variable [DecidableEq X]

/-- Restricting to any actual coarse set preserves the same global bound. -/
theorem card_inter_smallCellAssignments_le (b : X → B) (Ω : Finset X)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    ((smallCellAssignments b τ ∩ Ω).card : ℝ) ≤ Fintype.card B * τ := by
  exact (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left)).trans
    (card_smallCellAssignments_le b hτ)

/-- A fine threshold and a coarse volume floor give a relative small-cell
budget on the actual coarse set. Positivity of the volume is not needed
for this inequality; the allowed relative loss must be nonnegative. -/
theorem card_inter_smallCellAssignments_le_of_budget
    (b : X → B) (Ω : Finset X) {L N : ℕ} {ρfine ρcoarse ν : ℝ}
    (hρfine : 0 ≤ ρfine) (hν : 0 ≤ ν) (hlabels : Fintype.card B ≤ L)
    (hΩ : ρcoarse * N ≤ (Ω.card : ℝ))
    (hbudget : (L : ℝ) * ρfine ≤ ν * ρcoarse) :
    ((smallCellAssignments b (ρfine * N) ∩ Ω).card : ℝ) ≤ ν * Ω.card := by
  calc
    _ ≤ Fintype.card B * (ρfine * N) :=
      card_inter_smallCellAssignments_le b Ω (mul_nonneg hρfine (Nat.cast_nonneg N))
    _ = ((Fintype.card B : ℝ) * ρfine) * N := (mul_assoc _ _ _).symm
    _ ≤ ((L : ℝ) * ρfine) * N :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlabels) hρfine) (Nat.cast_nonneg N)
    _ ≤ (ν * ρcoarse) * N := mul_le_mul_of_nonneg_right hbudget (Nat.cast_nonneg N)
    _ = ν * (ρcoarse * N) := mul_assoc _ _ _
    _ ≤ ν * Ω.card := mul_le_mul_of_nonneg_left hΩ hν

omit [Fintype X] [Fintype B] [DecidableEq X] in
/-- Choose a positive fine-cell threshold after the coarse volume floor,
allowed relative loss, and label-count bound. The case `L = 0` is included. -/
theorem exists_small_cell_threshold (L : ℕ) {ρcoarse ν : ℝ}
    (hρcoarse : 0 < ρcoarse) (hν : 0 < ν) :
    ∃ ρfine : ℝ, 0 < ρfine ∧ (L : ℝ) * ρfine ≤ ν * ρcoarse := by
  let ρfine : ℝ := ν * ρcoarse / ((L : ℝ) + 1)
  have hden : 0 < (L : ℝ) + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg L) zero_lt_one
  have hfine : 0 < ρfine := div_pos (mul_pos hν hρcoarse) hden
  refine ⟨ρfine, hfine, ?_⟩
  calc
    (L : ℝ) * ρfine ≤ ((L : ℝ) + 1) * ρfine :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hfine.le
    _ = ν * ρcoarse := by
      rw [mul_comm]
      exact div_mul_cancel₀ _ hden.ne'

end SingletonTransfer.Regularity
