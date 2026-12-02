module

public import SingletonTransfer.Weighted.ChannelDeviation

/-! # Finite moments restricted to an actual event -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.WeightedKernel

open scoped BigOperators

universe u

variable {Y : Type u} [Fintype Y]

def eventMean (ν : Y → ℝ) (B : Finset Y) (g : Y → ℝ) : ℝ :=
  mean ν (fun y => indicator B y * g y)

theorem eventMean_eq_inner (ν : Y → ℝ) (B : Finset Y) (g : Y → ℝ) :
    eventMean ν B g = inner ν (indicator B) g := by
  simp only [eventMean, mean, inner, mul_assoc]

theorem eventMean_add (ν : Y → ℝ) (B : Finset Y) (g h : Y → ℝ) :
    eventMean ν B (fun y => g y + h y) = eventMean ν B g + eventMean ν B h := by
  simp only [eventMean, mul_add, mean_add]

theorem eventMean_const_mul (ν : Y → ℝ) (B : Finset Y) (c : ℝ) (g : Y → ℝ) :
    eventMean ν B (fun y => c * g y) = c * eventMean ν B g := by
  simp only [eventMean, mul_left_comm, mean_const_mul]

theorem eventMean_const (ν : Y → ℝ) (B : Finset Y) (c : ℝ) :
    eventMean ν B (fun _ => c) = c * mass ν B := by
  rw [eventMean, mean_mul_const, mean_indicator]
  ring

theorem eventMean_sub_const (ν : Y → ℝ) (B : Finset Y) (g : Y → ℝ) (c : ℝ) :
    eventMean ν B (fun y => g y - c) = eventMean ν B g - c * mass ν B := by
  simp only [eventMean, mul_sub, mean_sub, mean_mul_const, mean_indicator]
  ring

theorem eventMean_mono {ν : Y → ℝ} (hν : ∀ y, 0 ≤ ν y) (B : Finset Y)
    {g h : Y → ℝ} (hgh : ∀ y ∈ B, g y ≤ h y) : eventMean ν B g ≤ eventMean ν B h := by
  classical
  apply mean_mono hν
  intro y
  by_cases hy : y ∈ B
  · simpa [indicator, hy] using hgh y hy
  · simp [indicator, hy]

theorem eventMean_sq_le {ν : Y → ℝ} (hν : ∀ y, 0 ≤ ν y) (B : Finset Y) (g : Y → ℝ) :
    (eventMean ν B g) ^ 2 ≤ mass ν B * eventMean ν B (fun y => (g y) ^ 2) := by
  classical
  let ω := fun y => ν y * indicator B y
  have hω (y : Y) : 0 ≤ ω y := by
    dsimp [ω]
    by_cases hy : y ∈ B <;> simp [indicator, hy, hν y]
  have hh := weighted_sum_sq_le hω g
  have hsum : (∑ y, ω y) = mass ν B := mean_indicator ν B
  rw [hsum] at hh
  simpa only [ω, eventMean, mean, mul_assoc] using hh

end SingletonTransfer.WeightedKernel
