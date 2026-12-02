module

public import SingletonTransfer.Weighted.Sections

/-!
# Finite channels between different probability spaces

All operators and their norms are finite weighted sums. The two marginal
identities give preservation of constants and means and full L² contraction.
This allows the actual injection space and the original vertex space to have
different types and different cardinalities.
-/

@[expose] public section

namespace SingletonTransfer.WeightedChannel

open scoped BigOperators
open WeightedKernel

universe u v

variable {X : Type u} {Y : Type v} [Fintype X] [Fintype Y]

def apply (μ : X → ℝ) (K : Y → X → ℝ) (f : X → ℝ) (y : Y) : ℝ :=
  ∑ x, μ x * K y x * f x

def rowMass (μ : X → ℝ) (K : Y → X → ℝ) (y : Y) : ℝ :=
  ∑ x, μ x * K y x

def columnMass (ν : Y → ℝ) (K : Y → X → ℝ) (x : X) : ℝ :=
  ∑ y, ν y * K y x

def Stationary (μ : X → ℝ) (ν : Y → ℝ) (K : Y → X → ℝ) : Prop :=
  (∀ y, rowMass μ K y = 1) ∧ ∀ x, columnMass ν K x = 1

def MeanZeroBound (μ : X → ℝ) (ν : Y → ℝ) (K : Y → X → ℝ) (ρ : ℝ) : Prop :=
  ∀ f, mean μ f = 0 → normSq ν (apply μ K f) ≤ ρ ^ 2 * normSq μ f

omit [Fintype Y] in
theorem apply_add (μ : X → ℝ) (K : Y → X → ℝ) (f g : X → ℝ) (y : Y) :
    apply μ K (fun x => f x + g x) y = apply μ K f y + apply μ K g y := by
  simp only [apply, mul_add, Finset.sum_add_distrib]

omit [Fintype Y] in
theorem apply_sub (μ : X → ℝ) (K : Y → X → ℝ) (f g : X → ℝ) (y : Y) :
    apply μ K (fun x => f x - g x) y = apply μ K f y - apply μ K g y := by
  simp only [apply, mul_sub, Finset.sum_sub_distrib]

theorem Stationary.apply_const {μ : X → ℝ} {ν : Y → ℝ} {K : Y → X → ℝ}
    (hK : Stationary μ ν K) (c : ℝ) (y : Y) : apply μ K (fun _ => c) y = c := by
  simp only [apply, ← Finset.sum_mul]
  change rowMass μ K y * c = c
  rw [hK.1, one_mul]

theorem Stationary.apply_sub_const {μ : X → ℝ} {ν : Y → ℝ} {K : Y → X → ℝ}
    (hK : Stationary μ ν K) (f : X → ℝ) (c : ℝ) (y : Y) :
    apply μ K (fun x => f x - c) y = apply μ K f y - c := by
  rw [apply_sub, hK.apply_const]

theorem mean_apply (μ : X → ℝ) (ν : Y → ℝ) (K : Y → X → ℝ) (f : X → ℝ) :
    mean ν (apply μ K f) = ∑ x, μ x * f x * columnMass ν K x := by
  simp only [mean, apply, columnMass, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring

theorem Stationary.mean_apply {μ : X → ℝ} {ν : Y → ℝ} {K : Y → X → ℝ}
    (hK : Stationary μ ν K) (f : X → ℝ) :
    mean ν (apply μ K f) = mean μ f := by
  rw [WeightedChannel.mean_apply]
  simp only [hK.2, mul_one, mean]

theorem Stationary.normSq_apply_le {μ : X → ℝ} {ν : Y → ℝ} {K : Y → X → ℝ}
    (hK : Stationary μ ν K) (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ y, 0 ≤ ν y)
    (hpos : ∀ y x, 0 ≤ K y x) (f : X → ℝ) :
    normSq ν (apply μ K f) ≤ normSq μ f := by
  have hpoint (y : Y) : (apply μ K f y) ^ 2 ≤
      ∑ x, μ x * K y x * (f x) ^ 2 := by
    have h := weighted_sum_sq_le (fun x => mul_nonneg (hμ x) (hpos y x)) f
    change _ ≤ rowMass μ K y * _ at h
    simpa only [hK.1, one_mul, WeightedChannel.apply] using h
  calc
    normSq ν (apply μ K f) ≤
        ∑ y, ν y * ∑ x, μ x * K y x * (f x) ^ 2 :=
      Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hpoint y) (hν y)
    _ = ∑ x, μ x * (f x) ^ 2 * columnMass ν K x := by
      simp only [columnMass, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      ring
    _ = normSq μ f := by simp only [hK.2, mul_one, normSq]

omit [Fintype Y] in
theorem mean_apply_left {Z : Type*} [Fintype Z]
    (μ : X → ℝ) (ω : Z → ℝ) (K : Y → X → ℝ) (f : X × Z → ℝ) (y : Y) :
    mean ω (fun z => apply μ K (fun x => f (x, z)) y) =
      apply μ K (fun x => mean ω (fun z => f (x, z))) y := by
  simp only [mean, apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro z _
  ring

end SingletonTransfer.WeightedChannel
