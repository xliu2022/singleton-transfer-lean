module

public import SingletonTransfer.Regularity.HostPairRepairBudget

/-!
# One fixed positive gain and a finite geometric repair budget

The original triple colour count and the requested source edit tolerance
determine all energy and retention budgets before any raw or repaired pair
alphabet.  The number of possible high steps is finite, and the per-step
discard budget keeps more than half of the original vertices through that
many steps.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

/-- Scalar budgets for a genuine finite rank-three source-repair iteration.
The class-count threshold is at least three.  The repaired gain is half the
raw host gain obtained from retention at least one half. -/
theorem exists_rankThree_iteration_budget (c : ℕ) {ν : ℝ} (hν : 0 < ν) :
    ∃ (L m₀ : ℕ) (ξ ε : ℝ),
      0 < L ∧ 3 ≤ m₀ ∧ 0 < ξ ∧ 0 < ε ∧ ε < 1 ∧
      (L : ℝ) * ε < 1 / 4 ∧
      (c : ℝ) < ((ν / ((c : ℝ) + 1)) ^ 2 / 72) * L ∧
      ∀ m : ℕ, m₀ ≤ m →
        6 * c * ξ + 12 * c / (m : ℝ) ≤
          (ν / ((c : ℝ) + 1)) ^ 2 / 72 := by
  have hc : 0 < (c : ℝ) + 1 := by positivity
  have hδ : 0 < ν / ((c : ℝ) + 1) := div_pos hν hc
  let G : ℝ := (ν / ((c : ℝ) + 1)) ^ 2 / 36
  have hG : 0 < G := div_pos (sq_pos_of_pos hδ) (by norm_num)
  obtain ⟨ξ, hξ, m₀, hm₀, hbudget⟩ := exists_uniform_pair_repair_loss_budget c hG
  obtain ⟨L, hL⟩ := exists_nat_gt ((c : ℝ) / (G / 2))
  have hhalf : 0 < G / 2 := div_pos hG (by norm_num)
  have hcap : (c : ℝ) < (G / 2) * L := by
    have h := (div_lt_iff₀ hhalf).mp hL
    simpa only [mul_comm] using h
  have hLpos : 0 < L := by
    by_contra h
    have hzero : L = 0 := by omega
    rw [hzero, Nat.cast_zero, mul_zero] at hcap
    exact (Nat.cast_nonneg c).not_gt hcap
  let ε : ℝ := 1 / (4 * ((L : ℝ) + 1))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεhalf : (L : ℝ) * ε < 1 / 4 := by
    dsimp [ε]
    rw [mul_one_div, div_lt_div_iff₀ (by positivity : 0 < 4 * ((L : ℝ) + 1))
      (by norm_num : (0 : ℝ) < 4)]
    linarith
  have hεone : ε < 1 := by
    dsimp [ε]
    apply (div_lt_one (by positivity : 0 < 4 * ((L : ℝ) + 1))).mpr
    have hLnonneg : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    linarith
  refine ⟨L, max 3 m₀, ξ, ε, hLpos, Nat.le_max_left _ _, hξ, hε, hεone,
    hεhalf, ?_, ?_⟩
  · convert hcap using 1
    dsimp [G]
    ring
  · intro m hm
    have hb := hbudget m ((Nat.le_max_right _ _).trans hm)
    convert hb using 1
    dsimp [G]
    ring

/-- Any requested positive total discard tolerance can be paid while the
same energy gain and class-count budget remain independent of all pair
alphabets. Half of the tolerance is reserved for the initial geometry. -/
theorem exists_rankThree_iteration_budget_for_discard (c : ℕ)
    {ν ρ : ℝ} (hν : 0 < ν) (hρ : 0 < ρ) :
    ∃ (L m₀ : ℕ) (ξ ε : ℝ),
      0 < L ∧ 3 ≤ m₀ ∧ 0 < ξ ∧ 0 < ε ∧ ε < 1 ∧
      (L : ℝ) * ε < min (1 / 4) (ρ / 2) ∧
      (c : ℝ) < ((ν / ((c : ℝ) + 1)) ^ 2 / 72) * L ∧
      ∀ m : ℕ, m₀ ≤ m →
        6 * c * ξ + 12 * c / (m : ℝ) ≤
          (ν / ((c : ℝ) + 1)) ^ 2 / 72 := by
  obtain ⟨L, m₀, ξ, ε₀, hL, hm₀, hξ, hε₀, hε₀one, _hε₀sum, hcap, hbudget⟩ :=
    exists_rankThree_iteration_budget c hν
  let ρ₀ : ℝ := min (1 / 4) (ρ / 2)
  have hρ₀ : 0 < ρ₀ := lt_min (by norm_num) (div_pos hρ (by norm_num))
  let ε : ℝ := min ε₀ (ρ₀ / ((L : ℝ) + 1))
  have hden : 0 < (L : ℝ) + 1 := by positivity
  have hε : 0 < ε := lt_min hε₀ (div_pos hρ₀ hden)
  have hεone : ε < 1 := (min_le_left _ _).trans_lt hε₀one
  have hsum : (L : ℝ) * ε < ρ₀ := by
    have hle := mul_le_mul_of_nonneg_left
      (min_le_right ε₀ (ρ₀ / ((L : ℝ) + 1))) (show (0 : ℝ) ≤ L from Nat.cast_nonneg L)
    have hstrict : (L : ℝ) * (ρ₀ / ((L : ℝ) + 1)) < ρ₀ := by
      rw [← mul_div_assoc]
      apply (div_lt_iff₀ hden).mpr
      nlinarith only [hρ₀]
    exact hle.trans_lt hstrict
  exact ⟨L, m₀, ξ, ε, hL, hm₀, hξ, hε, hεone, hsum, hcap, hbudget⟩

/-- The source edit parameter gives a strictly positive uniform repaired
gain on the fixed original host. -/
theorem rankThree_repaired_gain_pos (c : ℕ) {ν : ℝ} (hν : 0 < ν) :
    0 < (ν / ((c : ℝ) + 1)) ^ 2 / 72 := by
  have h : 0 < ν / ((c : ℝ) + 1) := div_pos hν (by positivity)
  exact div_pos (sq_pos_of_pos h) (by norm_num)

end SingletonTransfer.Regularity
