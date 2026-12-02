module

public import SingletonTransfer.Regularity.GeneralHostMassBudget

/-!
# Alphabet-independent repair and finite-iteration budgets at every rank

The raw source gap and actual coface/collision decoder estimates determine
one positive repaired gain before any raw or repaired alphabet. A minimum
class count controls collisions, and a finite number of high steps fits
inside any requested positive total discard budget.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

/-- Uniform small edit and reciprocal class-count budgets for a positive
energy allowance. -/
theorem exists_linear_repair_loss_budget (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    {gain : ℝ} (hg : 0 < gain) :
    ∃ ξ : ℝ, 0 < ξ ∧ ∃ m₀ : ℕ, 0 < m₀ ∧ ∀ m : ℕ, m₀ ≤ m →
      A * ξ + B / (m : ℝ) ≤ gain / 2 := by
  let ξ : ℝ := gain / (4 * (A + 1))
  have hξ : 0 < ξ := by dsimp only [ξ]; positivity
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (4 * (B + 1) / gain)
  have hm₀pos : 0 < m₀ := by
    have hpos : (0 : ℝ) < 4 * (B + 1) / gain := by positivity
    exact_mod_cast hpos.trans hm₀
  refine ⟨ξ, hξ, m₀, hm₀pos, ?_⟩
  intro m hm
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr (hm₀pos.trans_le hm)
  have hlarge : 4 * (B + 1) < (m : ℝ) * gain :=
    (div_lt_iff₀ hg).mp (hm₀.trans_le (Nat.cast_le.mpr hm))
  have hfirst : A * ξ ≤ gain / 4 := by
    dsimp only [ξ]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (A + 1))).mpr
    nlinarith only [hg]
  have hsecond : B / (m : ℝ) ≤ gain / 4 := by
    apply (div_le_iff₀ hmpos).mpr
    nlinarith only [hlarge]
  linarith only [hfirst, hsecond]

/-- Actual rank-k decoder loss can be fixed below half a chosen positive
gain, before every later raw alphabet. The same threshold supplies the
crossing-mass lower bound and enough indices for rank-k faces. -/
theorem exists_uniform_rank_repair_loss_budget (k c : ℕ) {gain : ℝ} (hg : 0 < gain) :
    ∃ ξ : ℝ, 0 < ξ ∧ ∃ m₀ : ℕ,
      0 < m₀ ∧ k ≤ m₀ ∧ 2 * k.choose 2 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m →
        2 * c * ((k : ℝ) * ξ + (k.choose 2 : ℝ) / m) ≤ gain / 2 := by
  obtain ⟨ξ, hξ, m₁, hm₁, hbudget⟩ :=
    exists_linear_repair_loss_budget (2 * (c : ℝ) * k) (2 * (c : ℝ) * k.choose 2)
      (by positivity) (by positivity) hg
  refine ⟨ξ, hξ, max m₁ (max k (2 * k.choose 2)),
    hm₁.trans_le (Nat.le_max_left _ _),
    (Nat.le_max_left _ _).trans (Nat.le_max_right _ _),
    (Nat.le_max_right _ _).trans (Nat.le_max_right _ _), ?_⟩
  intro m hm
  have hb := hbudget m ((Nat.le_max_left _ _).trans hm)
  convert hb using 1
  ring

/-- Half of the fixed half-retention raw source gain. -/
def rankRepairedGain (k c : ℕ) (ν : ℝ) : ℝ :=
  (ν / ((c : ℝ) + 1)) ^ 2 * (1 / 2 : ℝ) ^ (k + 2)

theorem rankRepairedGain_pos (k c : ℕ) {ν : ℝ} (hν : 0 < ν) :
    0 < rankRepairedGain k c ν := by
  have hδ : 0 < ν / ((c : ℝ) + 1) := div_pos hν (by positivity)
  exact mul_pos (sq_pos_of_pos hδ) (pow_pos (by norm_num) _)

theorem two_mul_rankRepairedGain (k c : ℕ) (ν : ℝ) :
    2 * rankRepairedGain k c ν =
      (ν / ((c : ℝ) + 1)) ^ 2 * (1 / 2 : ℝ) ^ (k + 1) := by
  unfold rankRepairedGain
  rw [show k + 2 = (k + 1) + 1 by omega, pow_succ (1 / 2 : ℝ) (k + 1)]
  ring

/-- One actual iteration length, minimum class count, decoder tolerance
and local discard tolerance work at an arbitrary fixed rank. All depend
only on the original source colour count and requested error budgets. -/
theorem exists_rank_iteration_budget_for_discard (k c : ℕ)
    {ν ρ : ℝ} (hν : 0 < ν) (hρ : 0 < ρ) :
    ∃ (L m₀ : ℕ) (ξ ε : ℝ),
      0 < L ∧ 0 < m₀ ∧ k ≤ m₀ ∧ 2 * k.choose 2 ≤ m₀ ∧
      0 < ξ ∧ 0 < ε ∧ ε < 1 ∧
      (L : ℝ) * ε < min (1 / 4) (ρ / 2) ∧
      (c : ℝ) < rankRepairedGain k c ν * L ∧
      ∀ m : ℕ, m₀ ≤ m →
        2 * c * ((k : ℝ) * ξ + (k.choose 2 : ℝ) / m) ≤ rankRepairedGain k c ν := by
  have hgain := rankRepairedGain_pos k c hν
  obtain ⟨ξ, hξ, m₀, hm₀, hkm₀, hcollision, hbudget⟩ :=
    exists_uniform_rank_repair_loss_budget k c (show 0 < 2 * rankRepairedGain k c ν by positivity)
  obtain ⟨L, hL⟩ := exists_nat_gt ((c : ℝ) / rankRepairedGain k c ν)
  have hcap : (c : ℝ) < rankRepairedGain k c ν * L := by
    have h := (div_lt_iff₀ hgain).mp hL
    simpa only [mul_comm] using h
  have hLpos : 0 < L := by
    by_contra h
    have hzero : L = 0 := by omega
    rw [hzero, Nat.cast_zero, mul_zero] at hcap
    exact (Nat.cast_nonneg c).not_gt hcap
  let α : ℝ := min (1 / 4) (ρ / 2)
  have hα : 0 < α := lt_min (by norm_num) (div_pos hρ (by norm_num))
  let ε : ℝ := min (1 / 2) (α / ((L : ℝ) + 1))
  have hden : 0 < (L : ℝ) + 1 := by positivity
  have hε : 0 < ε := lt_min (by norm_num) (div_pos hα hden)
  have hεone : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hsum : (L : ℝ) * ε < α := by
    have hle := mul_le_mul_of_nonneg_left (min_le_right (1 / 2 : ℝ)
      (α / ((L : ℝ) + 1))) (show (0 : ℝ) ≤ L from Nat.cast_nonneg L)
    have hstrict : (L : ℝ) * (α / ((L : ℝ) + 1)) < α := by
      rw [← mul_div_assoc]
      apply (div_lt_iff₀ hden).mpr
      nlinarith only [hα]
    exact hle.trans_lt hstrict
  refine ⟨L, m₀, ξ, ε, hLpos, hm₀, hkm₀, hcollision, hξ, hε, hεone, hsum, hcap, ?_⟩
  intro m hm
  simpa only [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using hbudget m hm

end SingletonTransfer.Regularity
