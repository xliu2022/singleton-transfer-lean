module

public import SingletonTransfer.Weighted.GuardGap
public import SingletonTransfer.Theorems.RootClassGap

/-!
# Capacity gaps for the finite catalogue

Both root-class capacities dominate the scalar value at data density zero.
The explicit guard gap therefore leaves room for the loss from a sample of
`q²` colors in either the general or the ordinary palette class.
-/

@[expose] public section

namespace SingletonTransfer.Palette

universe u v
variable {k h q : ℕ} {ι : Type u} {W : ι → Type v}

theorem rootClassCapacity_nonneg (A : ∀ i, Palette k (W i)) (q : ℕ)
    (hA : ∀ i, (A i).tuples.Nonempty) : 0 ≤ rootClassCapacity A q :=
  FinitePalette.capacity_nonneg (rootModels_nonempty A q hA)

theorem ordinaryRootClassCapacity_nonneg (A : ∀ i, Palette k (W i)) (q : ℕ)
    (hA : ∀ i, (A i).tuples.Nonempty) : 0 ≤ ordinaryRootClassCapacity A q :=
  FinitePalette.capacity_nonneg (ordinaryRootModels_nonempty A q hA)

/-- The general root-class capacity is separated from the selector threshold
by more than the collision loss of a `q²`-color sample. -/
theorem threshold_add_collision_lt_rootClassCapacity (A : ∀ i, Palette k (W i))
    (hA : ∀ i, (A i).tuples.Nonempty) (hk : 3 ≤ k)
    (hq : SelectorParameters.Q k h ≤ q) :
    MomentBounds.threshold k (q : ℝ) + (k.choose 2 : ℝ) / (q : ℝ) ^ 2 <
      rootClassCapacity A q := by
  rw [rootClassCapacity_eq_phi A q (SelectorParameters.q_pos hk hq) (by omega) hA]
  have hg := SelectorParameters.guard_gap hk hq
  have hm := phi_mono q k (deficientCapacity_nonneg A hA)
  linarith only [hg, hm]

/-- The same strict gap holds for the symmetric rainbow root class. -/
theorem threshold_add_collision_lt_ordinaryRootClassCapacity
    (A : ∀ i, Palette k (W i)) (hA : ∀ i, (A i).tuples.Nonempty) (hk : 3 ≤ k)
    (hq : SelectorParameters.Q k h ≤ q) :
    MomentBounds.threshold k (q : ℝ) + (k.choose 2 : ℝ) / (q : ℝ) ^ 2 <
      ordinaryRootClassCapacity A q := by
  rw [ordinaryRootClassCapacity_eq_phi A q (SelectorParameters.q_pos hk hq) (by omega) hA]
  have hg := SelectorParameters.guard_gap hk hq
  have hm := phi_mono q k (ordinaryDeficientCapacity_nonneg A hA)
  linarith only [hg, hm]

/-- A target above the general capacity retains density above the selector
threshold after subtracting the exact sample loss, with natural sample size. -/
theorem threshold_lt_sub_sample_loss_of_rootClassCapacity_lt
    (A : ∀ i, Palette k (W i)) (hA : ∀ i, (A i).tuples.Nonempty) (hk : 3 ≤ k)
    (hq : SelectorParameters.Q k h ≤ q) {L : ℝ} (hL : rootClassCapacity A q < L) :
    MomentBounds.threshold k (q : ℝ) < L - (k.choose 2 : ℝ) / ((q ^ 2 : ℕ) : ℝ) := by
  rw [Nat.cast_pow]
  have hg := threshold_add_collision_lt_rootClassCapacity A hA hk hq
  linarith only [hg, hL]

/-- The corresponding sampling margin for the ordinary capacity. -/
theorem threshold_lt_sub_sample_loss_of_ordinaryRootClassCapacity_lt
    (A : ∀ i, Palette k (W i)) (hA : ∀ i, (A i).tuples.Nonempty) (hk : 3 ≤ k)
    (hq : SelectorParameters.Q k h ≤ q) {L : ℝ}
    (hL : ordinaryRootClassCapacity A q < L) :
    MomentBounds.threshold k (q : ℝ) < L - (k.choose 2 : ℝ) / ((q ^ 2 : ℕ) : ℝ) := by
  rw [Nat.cast_pow]
  have hg := threshold_add_collision_lt_ordinaryRootClassCapacity A hA hk hq
  linarith only [hg, hL]

end SingletonTransfer.Palette
