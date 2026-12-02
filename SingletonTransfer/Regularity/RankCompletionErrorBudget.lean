module

public import SingletonTransfer.Regularity.SuccessorRankAlphabet

/-!
# Numerical counting budgets for a full successor hierarchy

A single positive internal error cap pays both the entire lower counting
budget and the new rank's counting charge. Each requested rank error is
then intersected with that cap. Every quantity depends only on the actual
alphabet vector and numerical class count, before any host is supplied.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open scoped BigOperators

attribute [local instance] Classical.propDecidable

/-- Full profile cardinality is determined by the numerical class count. -/
theorem card_profile_eq_ordinal (I : Type*) [Fintype I] (s : ℕ) (a : ℕ → ℕ) :
    Fintype.card (Profile I s a) =
      Nat.card (Profile (Fin (Fintype.card I)) s a) := by
  have hi := card_profile I s a
  have ht : Nat.card (Profile (Fin (Fintype.card I)) s a) =
      ∏ j ∈ Finset.Icc 1 s, a j ^ (Fintype.card I).choose j := by
    simpa only [Fintype.card_eq_nat_card, Nat.card_fin] using
      card_profile (Fin (Fintype.card I)) s a
  exact hi.trans ht.symm

/-- All lower-rank counting coefficients, with their common profile volume. -/
def rankPrefixCountingWeight (r : ℕ) (a : ℕ → ℕ) (t : ℕ) : ℝ :=
  (∑ j ∈ Finset.Icc 2 (r + 1), (t.choose j : ℝ)) *
    Nat.card (Profile (Fin t) (r + 1) a)

theorem rankPrefixCountingWeight_nonneg (r : ℕ) (a : ℕ → ℕ) (t : ℕ) :
    0 ≤ rankPrefixCountingWeight r a t := by
  unfold rankPrefixCountingWeight
  positivity

/-- Enough weight for the full lower prefix and the one new rank. -/
def rankCompletionCountingWeight (r : ℕ) (a : ℕ → ℕ) (M t : ℕ) : ℝ :=
  rankPrefixCountingWeight r a t +
    (t.choose (r + 2) : ℝ) * Nat.card (Profile (Fin t) (r + 2) (successorRankAlphabet r a M))

theorem rankCompletionCountingWeight_nonneg (r : ℕ) (a : ℕ → ℕ) (M t : ℕ) :
    0 ≤ rankCompletionCountingWeight r a M t := by
  have := rankPrefixCountingWeight_nonneg r a t
  unfold rankCompletionCountingWeight
  positivity

/-- The common positive internal error cap. -/
def rankCompletionErrorCap (r : ℕ) (a : ℕ → ℕ) (M t : ℕ) (σ : ℝ) : ℝ :=
  σ / (2 * (rankCompletionCountingWeight r a M t + 1))

theorem rankCompletionErrorCap_pos (r : ℕ) (a : ℕ → ℕ) (M t : ℕ)
    {σ : ℝ} (hσ : 0 < σ) : 0 < rankCompletionErrorCap r a M t σ := by
  have := rankCompletionCountingWeight_nonneg r a M t
  unfold rankCompletionErrorCap
  positivity

theorem rankCompletionErrorCap_budget (r : ℕ) (a : ℕ → ℕ) (M t : ℕ)
    {σ : ℝ} (hσ : 0 < σ) :
    rankCompletionCountingWeight r a M t * rankCompletionErrorCap r a M t σ ≤ σ / 2 := by
  have hW := rankCompletionCountingWeight_nonneg r a M t
  have hden : 0 < 2 * (rankCompletionCountingWeight r a M t + 1) := by positivity
  have hmul : rankCompletionErrorCap r a M t σ *
      (2 * (rankCompletionCountingWeight r a M t + 1)) = σ :=
    div_mul_cancel₀ _ hden.ne'
  have hpos := rankCompletionErrorCap_pos r a M t hσ
  nlinarith only [hmul, hpos.le]

/-- Intersect each requested rank error with the same numerical counting cap. -/
def rankCompletionError (r : ℕ) (a : ℕ → ℕ) (M t : ℕ)
    (δ : ℕ → ℝ) (σ : ℝ) (j : ℕ) : ℝ :=
  min (δ j) (rankCompletionErrorCap r a M t σ)

theorem rankCompletionError_pos (r : ℕ) (a : ℕ → ℕ) (M t : ℕ)
    {δ : ℕ → ℝ} {σ : ℝ} {j : ℕ} (hδ : 0 < δ j) (hσ : 0 < σ) :
    0 < rankCompletionError r a M t δ σ j :=
  lt_min hδ (rankCompletionErrorCap_pos r a M t hσ)

theorem rankCompletionError_le (r : ℕ) (a : ℕ → ℕ) (M t : ℕ)
    (δ : ℕ → ℝ) (σ : ℝ) (j : ℕ) :
    rankCompletionError r a M t δ σ j ≤ δ j := min_le_left _ _

/-- The entire genuine lower-rank counting budget fits in half the
requested final profile balance. -/
theorem rankCompletionError_prefix_budget (r : ℕ) (a : ℕ → ℕ) (M t : ℕ)
    (δ : ℕ → ℝ) {σ : ℝ} (hσ : 0 < σ) :
    (∑ j ∈ Finset.Icc 2 (r + 1), (t.choose j : ℝ) *
      rankCompletionError r a M t δ σ j) *
        Nat.card (Profile (Fin t) (r + 1) a) ≤ σ / 2 := by
  have hcap := (rankCompletionErrorCap_pos r a M t hσ).le
  have hweight : rankPrefixCountingWeight r a t ≤ rankCompletionCountingWeight r a M t :=
    le_add_of_nonneg_right (by positivity)
  calc
    _ ≤ (∑ j ∈ Finset.Icc 2 (r + 1), (t.choose j : ℝ) *
        rankCompletionErrorCap r a M t σ) *
          Nat.card (Profile (Fin t) (r + 1) a) :=
      mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    _ = rankPrefixCountingWeight r a t * rankCompletionErrorCap r a M t σ := by
      rw [← Finset.sum_mul]
      unfold rankPrefixCountingWeight
      ring
    _ ≤ rankCompletionCountingWeight r a M t * rankCompletionErrorCap r a M t σ :=
      mul_le_mul_of_nonneg_right hweight hcap
    _ ≤ σ / 2 := rankCompletionErrorCap_budget r a M t hσ

/-- The new rank fits in the other half of the final profile balance. -/
theorem rankCompletionError_top_budget (r : ℕ) (a : ℕ → ℕ) (M t : ℕ)
    (δ : ℕ → ℝ) {σ : ℝ} (hσ : 0 < σ) :
    σ / 2 + (t.choose (r + 2) : ℝ) * rankCompletionError r a M t δ σ (r + 2) *
      Nat.card (Profile (Fin t) (r + 2) (successorRankAlphabet r a M)) ≤ σ := by
  have hcap := (rankCompletionErrorCap_pos r a M t hσ).le
  have hweight : (t.choose (r + 2) : ℝ) *
      Nat.card (Profile (Fin t) (r + 2) (successorRankAlphabet r a M)) ≤
        rankCompletionCountingWeight r a M t :=
    le_add_of_nonneg_left (rankPrefixCountingWeight_nonneg r a t)
  have htop : (t.choose (r + 2) : ℝ) * rankCompletionError r a M t δ σ (r + 2) *
      Nat.card (Profile (Fin t) (r + 2) (successorRankAlphabet r a M)) ≤ σ / 2 := by
    calc
      _ = ((t.choose (r + 2) : ℝ) *
          Nat.card (Profile (Fin t) (r + 2) (successorRankAlphabet r a M))) *
            rankCompletionError r a M t δ σ (r + 2) := by ring
      _ ≤ ((t.choose (r + 2) : ℝ) *
          Nat.card (Profile (Fin t) (r + 2) (successorRankAlphabet r a M))) *
            rankCompletionErrorCap r a M t σ :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ ≤ rankCompletionCountingWeight r a M t * rankCompletionErrorCap r a M t σ :=
        mul_le_mul_of_nonneg_right hweight hcap
      _ ≤ σ / 2 := rankCompletionErrorCap_budget r a M t hσ
  linarith

end SingletonTransfer.Regularity.ComplexPartition
