module

public import SingletonTransfer.Weighted.RectangularPiKernel
public import SingletonTransfer.Weighted.ChannelCenteredNorm

/-! # Actual conditional coordinate laws from a stationary finite channel -/

@[expose] public section

namespace SingletonTransfer.WeightedChannel

open scoped BigOperators
open WeightedKernel

universe u v w

def conditionalWeight {X : Type u} {Y : Type v}
    (μ : X → ℝ) (K : Y → X → ℝ) (y : Y) (x : X) : ℝ := μ x * K y x

theorem conditionalWeight_probability {X : Type u} {Y : Type v}
    [Fintype X] [Fintype Y] {μ : X → ℝ} {ν : Y → ℝ} {K : Y → X → ℝ}
    (hμ : ∀ x, 0 ≤ μ x) (hK : Stationary μ ν K) (hpos : ∀ y x, 0 ≤ K y x)
    (y : Y) : Palette.IsProbabilityWeight (conditionalWeight μ K y) :=
  ⟨fun x => mul_nonneg (hμ x) (hpos y x), hK.1 y⟩

theorem mean_conditionalWeight {X : Type u} {Y : Type v} [Fintype X]
    (μ : X → ℝ) (K : Y → X → ℝ) (y : Y) (f : X → ℝ) :
    mean (conditionalWeight μ K y) f = apply μ K f y := rfl

theorem mean_normSq_conditionalWeight {X : Type u} {Y : Type v}
    [Fintype X] [Fintype Y] {μ : X → ℝ} {ν : Y → ℝ} {K : Y → X → ℝ}
    (hK : Stationary μ ν K) (f : X → ℝ) :
    mean ν (fun y => normSq (conditionalWeight μ K y) f) = normSq μ f :=
  hK.mean_apply (fun x => (f x) ^ 2)

theorem piWeight_conditionalWeight {ι : Type w} [Fintype ι]
    {X : ι → Type u} {Y : ι → Type v}
    (μ : ∀ i, X i → ℝ) (K : ∀ i, Y i → X i → ℝ) (a : ∀ i, Y i) (x : ∀ i, X i) :
    piWeight (fun i => conditionalWeight (μ i) (K i) (a i)) x =
      piWeight μ x * piKernel K a x := by
  simp only [piWeight, conditionalWeight, piKernel, Finset.prod_mul_distrib]

theorem mean_pi_conditionalWeight {ι : Type w} [Fintype ι] [DecidableEq ι]
    {X : ι → Type u} {Y : ι → Type v} [∀ i, Fintype (X i)]
    (μ : ∀ i, X i → ℝ) (K : ∀ i, Y i → X i → ℝ) (a : ∀ i, Y i)
    (f : (∀ i, X i) → ℝ) :
    mean (piWeight (fun i => conditionalWeight (μ i) (K i) (a i))) f =
      apply (piWeight μ) (piKernel K) f a := by
  simp only [mean, piWeight_conditionalWeight, apply]

end SingletonTransfer.WeightedChannel
