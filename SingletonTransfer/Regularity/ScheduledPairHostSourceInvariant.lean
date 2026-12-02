module

public import SingletonTransfer.Regularity.PairHostSourceProgress

/-!
# Actual source iteration with output-dependent tests

The test count is evaluated on each actual pair alphabet and class count.
The cumulative geometric and divisibility conditions concern the same
state as the scheduled regularity condition.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.PairHostGeometry

universe u v z

variable {Host : Type v} [Fintype Host]

/-- The actual invariant with tests scheduled on the current geometry. -/
def ScheduledSourceIterationInv (q : ℕ → ℕ → ℕ) (η : ℕ → ℕ → ℝ)
    {C : Type z} (f : Host → C) (m₀ d : ℕ) (α ε : ℝ) (i : ℕ)
    (S : PairHostGeometry.{u, v} Host) : Prop :=
  S.Good (q S.alphabet (Fintype.card S.Index))
      (η S.alphabet (Fintype.card S.Index)) (1 / 2) ∧
    m₀ ≤ Fintype.card S.Index ∧ S.CapturesRoot f ∧
    S.DiscardBudget (α + (i : ℝ) * ε) ∧ d ∣ S.order

/-- Scheduled tests do not alter the actual half-retention ledger. -/
theorem ScheduledSourceIterationInv.discard_half
    {q : ℕ → ℕ → ℕ} {m₀ d i L : ℕ} {η : ℕ → ℕ → ℝ}
    {C : Type z} {f : Host → C} {α ε : ℝ}
    {S : PairHostGeometry.{u, v} Host}
    (h : ScheduledSourceIterationInv q η f m₀ d α ε i S)
    (hε : 0 ≤ ε) (hα : α ≤ 1 / 4) (hsum : (L : ℝ) * ε < α) (hi : i ≤ L) :
    S.DiscardBudget (1 / 2) := by
  apply h.2.2.2.1.mono
  have hi' := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hε
  linarith only [hi', hsum, hα]

/-- Any requested total discard budget survives an early successful stop. -/
theorem ScheduledSourceIterationInv.discard_total
    {q : ℕ → ℕ → ℕ} {m₀ d i L : ℕ} {η : ℕ → ℕ → ℝ}
    {C : Type z} {f : Host → C} {α ε ρ : ℝ}
    {S : PairHostGeometry.{u, v} Host}
    (h : ScheduledSourceIterationInv q η f m₀ d α ε i S)
    (hε : 0 ≤ ε) (hα : α ≤ ρ / 2) (hsum : (L : ℝ) * ε < α) (hi : i ≤ L) :
    S.DiscardBudget ρ := by
  apply h.2.2.2.1.mono
  have hi' := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hε
  linarith only [hi', hsum, hα]

end SingletonTransfer.Regularity.PairHostGeometry
