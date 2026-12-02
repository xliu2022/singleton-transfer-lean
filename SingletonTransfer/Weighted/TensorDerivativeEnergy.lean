module

public import SingletonTransfer.Weighted.TensorDerivative
public import SingletonTransfer.Weighted.HigherLevels

/-! # Orthogonal decomposition and external contraction of actual derivative energy -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.TensorDerivative

open scoped BigOperators
open WeightedKernel

universe u v w z

variable {X : Type u} {Y : Type v} [Fintype X] [Fintype Y]

def headMean (μ : X → ℝ) {t : ℕ} (f : (Fin (t + 1) → X) → ℝ) (z : Fin t → X) : ℝ :=
  mean μ (fun x => f (Fin.cons x z))

def headRemainder (μ : X → ℝ) {t : ℕ} (f : (Fin (t + 1) → X) → ℝ)
    (x : X) (z : Fin t → X) : ℝ := f (Fin.cons x z) - headMean μ f z

def headOutput (μ : X → ℝ) (K : Y → X → ℝ) {t : ℕ}
    (f : (Fin (t + 1) → X) → ℝ) (y : Y) (z : Fin t → X) : ℝ :=
  WeightedChannel.apply μ K (fun x => f (Fin.cons x z)) y

theorem energy_succ (μ : X → ℝ) (ν : Y → ℝ) (K : Y → X → ℝ)
    {t : ℕ} (f : (Fin (t + 1) → X) → ℝ) :
    energy μ ν K f =
      normSq (prodWeight μ (piWeight (fun _ : Fin t => ν)))
        (fun p => WeightedChannel.apply (piWeight (fun _ : Fin t => μ))
          (WeightedChannel.piKernel (fun _ : Fin t => K)) (headRemainder μ f p.1) p.2) +
      mean ν (fun y => energy μ ν K (headOutput μ K f y)) := by
  unfold energy normSq
  change (∑ d : (X × (Fin t → Y)) ⊕ (Y × Space X Y t), _) = _
  rw [Fintype.sum_sum_type]
  congr 1
  rw [Fintype.sum_prod_type]
  simp only [weight, derivative, mean, Finset.mul_sum, mul_assoc]
  rfl

theorem energy_nonneg {μ : X → ℝ} {ν : Y → ℝ} (K : Y → X → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ y, 0 ≤ ν y) {t : ℕ} (f : (Fin t → X) → ℝ) :
    0 ≤ energy μ ν K f := normSq_nonneg (weight_nonneg hμ hν t) _

omit [Fintype Y] in
theorem derivative_mean_eq_zero {A : Type w} [Fintype A]
    (μ : X → ℝ) (K : Y → X → ℝ) {t : ℕ} (ω : A → ℝ)
    (g : A → (Fin t → X) → ℝ) (hg : ∀ z, mean ω (fun a => g a z) = 0)
    (d : Space X Y t) : mean ω (fun a => derivative μ K (g a) d) = 0 := by
  rw [← derivative_mean]
  have he : (fun z => mean ω (fun a => g a z)) = fun _ => 0 := funext hg
  rw [he, derivative_zero]

theorem energy_mean_decomposition {A : Type w} [Fintype A]
    (μ : X → ℝ) (ν : Y → ℝ) (K : Y → X → ℝ)
    {ω : A → ℝ} (hω : Palette.IsProbabilityWeight ω) {t : ℕ}
    (f : (Fin t → X) → ℝ) (g : A → (Fin t → X) → ℝ)
    (hg : ∀ z, mean ω (fun a => g a z) = 0) :
    mean ω (fun a => energy μ ν K (fun z => f z + g a z)) =
      energy μ ν K f + mean ω (fun a => energy μ ν K (g a)) := by
  have h := normSq_prod_decomposition_right (weight μ ν t) hω
    (derivative μ K f) (fun p : A × Space X Y t => derivative μ K (g p.1) p.2)
    (derivative_mean_eq_zero μ K ω g hg)
  simpa only [normSq_prod, energy, derivative_add, mean] using h

/-- Averaging an external centered variable through a channel contracts
every actual derivative, and hence their summed energy, by the same factor. -/
theorem energy_external_bound {A : Type w} {B : Type z} [Fintype A] [Fintype B]
    {μ : X → ℝ} {ν : Y → ℝ} (K : Y → X → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ y, 0 ≤ ν y)
    {ω : A → ℝ} {β : B → ℝ} {L : B → A → ℝ} {ε : ℝ}
    (hL : WeightedChannel.MeanZeroBound ω β L ε) {t : ℕ}
    (g : A → (Fin t → X) → ℝ) (hg : ∀ z, mean ω (fun a => g a z) = 0) :
    mean β (fun b => energy μ ν K (fun z => WeightedChannel.apply ω L (fun a => g a z) b)) ≤
      ε ^ 2 * mean ω (fun a => energy μ ν K (g a)) := by
  have hpoint (d : Space X Y t) := hL (fun a => derivative μ K (g a) d)
    (derivative_mean_eq_zero μ K ω g hg d)
  calc
    _ = mean (weight μ ν t) (fun d =>
        normSq β (WeightedChannel.apply ω L (fun a => derivative μ K (g a) d))) := by
      change mean β (fun b => mean (weight μ ν t) (fun d =>
        (derivative μ K (fun z => WeightedChannel.apply ω L (fun a => g a z) b) d) ^ 2)) = _
      rw [mean_swap]
      simp only [derivative_external_apply, normSq, mean]
    _ ≤ mean (weight μ ν t) (fun d => ε ^ 2 * normSq ω (fun a => derivative μ K (g a) d)) :=
      mean_mono (weight_nonneg hμ hν t) hpoint
    _ = ε ^ 2 * mean ω (fun a => energy μ ν K (g a)) := by
      rw [mean_const_mul]
      congr 1
      change mean (weight μ ν t) (fun d => mean ω (fun a => (derivative μ K (g a) d) ^ 2)) = _
      rw [mean_swap]
      rfl

end SingletonTransfer.TensorDerivative
