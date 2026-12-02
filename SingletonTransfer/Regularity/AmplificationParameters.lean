module

public import SingletonTransfer.Regularity.TwoScaleFaceRegularity

/-!
# Top-error choices independent of a later positive density

A union test count chosen after the lower density balances the discrepancy
term against the overlap term. The top error itself is chosen beforehand.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

/-- A test count balances `δ/q` against `(q-1)μ²` with `δ=ε²/4`.
The positive tolerance `ε` is fixed before the arbitrary positive `μ`. -/
theorem exists_union_amplification_count {ε μ : ℝ} (hε : 0 < ε) (hμ : 0 < μ) :
    ∃ q : ℕ, 0 < q ∧
      (ε ^ 2 / 4) / (q : ℝ) + ((q : ℝ) - 1) * μ ^ 2 ≤ ε * μ := by
  let q : ℕ := ⌊(ε / 2) / μ⌋₊ + 1
  have hq : 0 < q := Nat.succ_pos _
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hbelow : (ε / 2) / μ < (q : ℝ) := by
    simpa only [q, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one ((ε / 2) / μ)
  have hlower : ε / 2 ≤ (q : ℝ) * μ := (div_le_iff₀ hμ).mp hbelow.le
  have habove : (q : ℝ) - 1 ≤ (ε / 2) / μ := by
    simpa only [q, Nat.cast_add, Nat.cast_one, add_sub_cancel_right] using
      Nat.floor_le (div_nonneg (by positivity : 0 ≤ ε / 2) hμ.le)
  have hupper : ((q : ℝ) - 1) * μ ≤ ε / 2 := (le_div_iff₀ hμ).mp habove
  have hfirst : (ε ^ 2 / 4) / (q : ℝ) ≤ ε * μ / 2 := by
    apply (div_le_iff₀ hqR).mpr
    have hprod := mul_le_mul_of_nonneg_left hlower (by positivity : 0 ≤ ε / 2)
    nlinarith only [hprod]
  have hsecond : ((q : ℝ) - 1) * μ ^ 2 ≤ ε * μ / 2 := by
    have hprod := mul_le_mul_of_nonneg_right hupper hμ.le
    nlinarith only [hprod]
  exact ⟨q, hq, by linarith only [hfirst, hsecond]⟩

/-- Explicit quantifier order: choose a positive top tolerance first;
afterward every lower density admits a suitable finite union test count. -/
theorem exists_top_tolerance_for_union_amplification {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ μ : ℝ, 0 < μ →
      ∃ q : ℕ, 0 < q ∧ δ / (q : ℝ) + ((q : ℝ) - 1) * μ ^ 2 ≤ ε * μ :=
  ⟨ε ^ 2 / 4, by positivity, fun _ hμ => exists_union_amplification_count hε hμ⟩

end SingletonTransfer.Regularity
