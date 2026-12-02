module

public import SingletonTransfer.Regularity.RankThreeReducedFamily
public import SingletonTransfer.Regularity.BalancedProfileEdits
public import SingletonTransfer.Regularity.UnaryBoundaryRelations
public import SingletonTransfer.Regularity.ScheduledRankTwoApproximation

/-!
# Lower regularity requests for the final rank-three reduction

The pair error is chosen after both the final pair alphabet and final
number of classes. This supplies an arbitrarily small actual profile
balance error, even when the iteration maintains only the coarser balance
invariant one half. The same regularity retains the one-test condition
needed by actual embedding.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open scoped BigOperators
open PartiteComplex FacePartition

universe u v

attribute [local instance] Classical.propDecidable

variable {I : Type u} [Fintype I] [LinearOrder I] {V : I → Type v}
  [∀ i, Fintype (V i)] {a : ℕ → ℕ} {s q : ℕ}

/-- Positive many-test hierarchy regularity includes one-test regularity
on the same actual lower boundaries and at the same errors. -/
theorem RegularCells.one_test {P : Labeling V s a} {δ : ℕ → ℝ}
    (h : RegularCells P (fun _ => q) δ) (hq : 0 < q) :
    RegularCells P (fun _ => 1) δ := by
  rw [regularCells_iff_faceTest] at h ⊢
  intro p X hX hXs hΩ
  exact regularOn_faceTest_of_le (V := V) (e := (⟨X, rfl⟩ : Face X.card I))
    (h p X hX hXs hΩ) (by decide) hq

/-- A requested actual complete-profile balance at the final pair and
index counts. It is positive whenever the pair alphabet and error are. -/
def rankTwoFinalCountingError (M t : ℕ) (σ : ℝ) : ℝ :=
  countingErrorBudget (fun _ : Unit => t.choose 2) ((M : ℝ) ^ t.choose 2) σ

theorem rankTwoFinalCountingError_pos {M : ℕ} (hM : 0 < M) (t : ℕ)
    {σ : ℝ} (hσ : 0 < σ) : 0 < rankTwoFinalCountingError M t σ :=
  countingErrorBudget_pos _ (pow_pos (Nat.cast_pos.mpr hM) _) hσ

variable [∀ i, Nonempty (V i)]

/-- The final actual pair regularity implies the requested sharp balance;
the maintained iteration balance is not used for this inference. -/
theorem balancedProfiles_rankTwo_of_final_error
    {M : ℕ} (hM : 0 < M) (P : Labeling V 2 (rankTwoAlphabet M))
    {η σ : ℝ} (hq : 0 < q) (hη : 0 ≤ η) (hσ0 : 0 < σ) (hσ : σ < 1)
    (hreg : RegularCells P (fun _ => q) (fun _ => η))
    (hηbound : η ≤ rankTwoFinalCountingError M (Fintype.card I) σ) :
    BalancedProfiles P σ := by
  have hbudget := sum_countingErrorBudget_le (fun _ : Unit => (Fintype.card I).choose 2)
    (pow_pos (Nat.cast_pos.mpr hM) ((Fintype.card I).choose 2)) hσ0
  have hbudget' : ((Fintype.card I).choose 2 : ℝ) *
      rankTwoFinalCountingError M (Fintype.card I) σ ≤
        σ / (M : ℝ) ^ (Fintype.card I).choose 2 := by
    simpa only [Finset.univ_unique, Finset.sum_singleton, rankTwoFinalCountingError]
      using hbudget
  have ha : ∀ j ∈ Finset.Icc 2 2, 0 < rankTwoAlphabet M j := by
    intro j hj
    have hj2 : j = 2 := (Finset.mem_Icc.mp hj).2.antisymm (Finset.mem_Icc.mp hj).1
    simpa only [hj2, rankTwoAlphabet_two] using hM
  apply balancedProfiles_of_regularCells P (fun _ => q) (fun _ => η)
    (rankTwoAlphabet_one M) ha (fun _ _ _ => hq) (fun _ _ => hη) hreg hσ
  have hc := card_profile_rankTwo I (rankTwoAlphabet M) (rankTwoAlphabet_one M)
  rw [rankTwoAlphabet_two] at hc
  rw [Finset.Icc_self, Finset.sum_singleton, hc, Nat.cast_pow]
  exact (mul_le_mul_of_nonneg_left hηbound (Nat.cast_nonneg _)).trans hbudget'

end SingletonTransfer.Regularity.ComplexPartition
