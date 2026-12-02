module

public import SingletonTransfer.Regularity.UnaryRepresentativeWeights

/-! An actual cell of definite mass gives a uniform bound on every atom. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Regularity.UnaryPartition

open WeightedKernel Reduced.Sampling

universe u
variable {X : Type u} [Fintype X] [Nonempty X]

/-- Positive selected mass bounds every atom of its conditional uniform law. -/
theorem cellWeight_le_of_labelMass_ge (P : UnaryPartition X) (a : Fin P.size)
    {α : ℝ} (hα : 0 < α) (ha : α ≤ P.labelMass a) (x : X) :
    P.cellWeight a x ≤ 1 / (α * Fintype.card X) := by
  have hn : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  have hcard : α * Fintype.card X ≤ (labelCell P.label a).card := by
    rw [P.labelMass_eq] at ha
    exact (le_div_iff₀ hn).mp ha
  exact (P.cellWeight_le_inv_card a x).trans
    (by simpa only [one_div] using one_div_le_one_div_of_le (mul_pos hα hn) hcard)

end SingletonTransfer.Regularity.UnaryPartition
