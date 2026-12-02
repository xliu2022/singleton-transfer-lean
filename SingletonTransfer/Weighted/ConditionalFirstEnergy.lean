module

public import SingletonTransfer.Weighted.FinFirstEnergy
public import SingletonTransfer.Weighted.ConditionalChannelWeights
public import SingletonTransfer.Weighted.TensorDerivativeBounds

/-!
# Conditional first-level energy is bounded by actual derivative energy

Each conditional law is the original weight multiplied by a channel row.
The average first-level energy is controlled without a factor depending on
the number of coordinates.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.TensorDerivative

open scoped BigOperators
open WeightedKernel

universe u v

variable {X : Type u} {Y : Type v} [Fintype X] [Fintype Y]

def conditionalEnergy (μ : X → ℝ) (K : Y → X → ℝ) {t : ℕ}
    (f : (Fin t → X) → ℝ) (a : Fin t → Y) : ℝ :=
  firstEnergy (fun i => WeightedChannel.conditionalWeight μ K (a i)) f

omit [Fintype Y] in
theorem conditionalEnergy_succ (μ : X → ℝ) (K : Y → X → ℝ) {t : ℕ}
    (f : (Fin (t + 1) → X) → ℝ) (y : Y) (a : Fin t → Y) :
    conditionalEnergy μ K f (Fin.cons y a) =
      normSq (WeightedChannel.conditionalWeight μ K y)
        (firstLevel (fun i : Fin (t + 1) => WeightedChannel.conditionalWeight μ K
          ((Fin.cons y a : Fin (t + 1) → Y) i)) f 0) +
      conditionalEnergy μ K (headOutput μ K f y) a := by
  unfold conditionalEnergy
  rw [firstEnergy_fin_succ]
  rfl

theorem conditional_head_norm_le {μ : X → ℝ} {ν : Y → ℝ} {K : Y → X → ℝ}
    (hμ : ∀ x, 0 ≤ μ x) (hK : WeightedChannel.Stationary μ ν K)
    (hpos : ∀ y x, 0 ≤ K y x) {t : ℕ}
    (f : (Fin (t + 1) → X) → ℝ) (y : Y) (a : Fin t → Y) :
    normSq (WeightedChannel.conditionalWeight μ K y)
      (firstLevel (fun i : Fin (t + 1) => WeightedChannel.conditionalWeight μ K
        ((Fin.cons y a : Fin (t + 1) → Y) i)) f 0) ≤
    normSq (WeightedChannel.conditionalWeight μ K y)
      (fun x => WeightedChannel.apply (piWeight (fun _ : Fin t => μ))
        (WeightedChannel.piKernel (fun _ : Fin t => K)) (headRemainder μ f x) a) := by
  let ω := WeightedChannel.conditionalWeight μ K y
  let π := piWeight (fun i => WeightedChannel.conditionalWeight μ K (a i))
  let A : X → ℝ := fun x => mean π (fun z => f (Fin.cons x z))
  let c := mean π (headMean μ f)
  let D : X → ℝ := fun x => WeightedChannel.apply (piWeight (fun _ : Fin t => μ))
    (WeightedChannel.piKernel (fun _ : Fin t => K)) (headRemainder μ f x) a
  have hω : Palette.IsProbabilityWeight ω := WeightedChannel.conditionalWeight_probability hμ hK hpos y
  have hD (x : X) : D x = A x - c := by
    rw [show D x = mean π (headRemainder μ f x) from
      (WeightedChannel.mean_pi_conditionalWeight (fun _ : Fin t => μ) (fun _ => K) a _).symm]
    exact mean_sub _ _ _
  have hDmean : mean ω D = mean ω A - c := by
    change mean ω (fun x => D x) = _
    simp_rw [hD]
    exact mean_sub_const_eq hω A c
  have hfirst (x : X) :
      firstLevel (fun i : Fin (t + 1) => WeightedChannel.conditionalWeight μ K
        ((Fin.cons y a : Fin (t + 1) → Y) i)) f 0 x =
        D x - mean ω D := by
    unfold firstLevel
    rw [coordinateMean_fin_zero hω, mean_pi_fin_succ_varying]
    change A x - mean ω A = D x - mean ω D
    rw [hD, hDmean]
    ring
  rw [funext hfirst]
  change normSq ω (fun x => D x - mean ω D) ≤ normSq ω D
  rw [WeightedChannel.normSq_centered hω]
  linarith [sq_nonneg (mean ω D)]

/-- Exact averaging of the original-vertex coordinate after integrating out
the channel output. -/
theorem mean_conditional_head_norm {μ : X → ℝ} {ν : Y → ℝ} {K : Y → X → ℝ}
    (hK : WeightedChannel.Stationary μ ν K) {t : ℕ}
    (D : X → (Fin t → Y) → ℝ) :
    mean ν (fun y => mean (piWeight (fun _ : Fin t => ν))
      (fun a => normSq (WeightedChannel.conditionalWeight μ K y) (fun x => D x a))) =
    normSq (prodWeight μ (piWeight (fun _ : Fin t => ν))) (fun p => D p.1 p.2) := by
  rw [mean_swap]
  simp_rw [WeightedChannel.mean_normSq_conditionalWeight hK]
  exact (normSq_prod_swap μ (piWeight (fun _ : Fin t => ν))
    (fun p : X × (Fin t → Y) => D p.1 p.2)).symm

theorem mean_conditionalEnergy_le {μ : X → ℝ} {ν : Y → ℝ} {K : Y → X → ℝ}
    (hμ : ∀ x, 0 ≤ μ x) (hν : Palette.IsProbabilityWeight ν)
    (hK : WeightedChannel.Stationary μ ν K) (hpos : ∀ y x, 0 ≤ K y x)
    {t : ℕ} (f : (Fin t → X) → ℝ) :
    mean (piWeight (fun _ : Fin t => ν)) (conditionalEnergy μ K f) ≤ energy μ ν K f := by
  induction t with
  | zero =>
    rw [energy_zero]
    change mean (piWeight (fun _ : Fin 0 => ν))
      (fun a => firstEnergy (fun i => WeightedChannel.conditionalWeight μ K (a i)) f) ≤ 0
    simp only [firstEnergy_fin_zero, mean_const (isProbabilityWeight_pi (fun _ => hν)), le_refl]
  | succ t ih =>
    let D : X → (Fin t → Y) → ℝ := fun x a =>
      WeightedChannel.apply (piWeight (fun _ : Fin t => μ))
        (WeightedChannel.piKernel (fun _ : Fin t => K)) (headRemainder μ f x) a
    have hpoint (y : Y) (a : Fin t → Y) :
        conditionalEnergy μ K f (Fin.cons y a) ≤
          normSq (WeightedChannel.conditionalWeight μ K y) (fun x => D x a) +
            conditionalEnergy μ K (headOutput μ K f y) a := by
      rw [conditionalEnergy_succ]
      exact add_le_add (conditional_head_norm_le hμ hK hpos f y a) le_rfl
    have havg := mean_mono hν.1 (fun y =>
      mean_mono (isProbabilityWeight_pi (fun _ : Fin t => hν)).1 (hpoint y))
    rw [mean_pi_fin_succ]
    calc
      _ ≤ mean ν (fun y => mean (piWeight (fun _ : Fin t => ν))
          (fun a => normSq (WeightedChannel.conditionalWeight μ K y) (fun x => D x a) +
            conditionalEnergy μ K (headOutput μ K f y) a)) := havg
      _ = normSq (prodWeight μ (piWeight (fun _ : Fin t => ν))) (fun p => D p.1 p.2) +
          mean ν (fun y => mean (piWeight (fun _ : Fin t => ν))
            (conditionalEnergy μ K (headOutput μ K f y))) := by
        simp_rw [mean_add]
        rw [mean_conditional_head_norm hK D]
      _ ≤ normSq (prodWeight μ (piWeight (fun _ : Fin t => ν))) (fun p => D p.1 p.2) +
          mean ν (fun y => energy μ ν K (headOutput μ K f y)) :=
        add_le_add le_rfl (mean_mono hν.1 (fun y => ih (headOutput μ K f y)))
      _ = energy μ ν K f := (energy_succ μ ν K f).symm

end SingletonTransfer.TensorDerivative
