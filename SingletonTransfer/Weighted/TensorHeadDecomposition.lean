module

public import SingletonTransfer.Weighted.TensorDerivativeEnergy
public import SingletonTransfer.Weighted.ChannelCenteredNorm

/-! # Head/tail orthogonality for the finite tensor derivative -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.TensorDerivative

open scoped BigOperators
open WeightedKernel

universe u v

variable {X : Type u} {Y : Type v} [Fintype X] [Fintype Y]

omit [Fintype Y] in
theorem headRemainder_mean_zero {μ : X → ℝ} (hμ : Palette.IsProbabilityWeight μ)
    {t : ℕ} (f : (Fin (t + 1) → X) → ℝ) (z : Fin t → X) :
    mean μ (fun x => headRemainder μ f x z) = 0 := by
  unfold headRemainder
  rw [mean_sub_const_eq hμ]
  exact sub_self _

omit [Fintype Y] in
theorem mean_headMean (μ : X → ℝ) {t : ℕ} (f : (Fin (t + 1) → X) → ℝ) :
    mean (piWeight (fun _ : Fin t => μ)) (headMean μ f) =
      mean (piWeight (fun _ : Fin (t + 1) => μ)) f := by
  rw [mean_pi_fin_succ]
  exact mean_swap _ _ _

omit [Fintype Y] in
theorem normSq_cons_eq (μ : X → ℝ) {t : ℕ} (f : (Fin (t + 1) → X) → ℝ) :
    normSq (piWeight (fun _ : Fin (t + 1) => μ)) f =
      normSq (prodWeight μ (piWeight (fun _ : Fin t => μ))) (fun p => f (Fin.cons p.1 p.2)) := by
  rw [normSq_prod]
  exact mean_pi_fin_succ μ (fun z => (f z) ^ 2)

omit [Fintype Y] in
theorem normSq_head_decomposition {μ : X → ℝ} (hμ : Palette.IsProbabilityWeight μ)
    {t : ℕ} (f : (Fin (t + 1) → X) → ℝ) :
    normSq (piWeight (fun _ : Fin (t + 1) => μ)) f =
      normSq (piWeight (fun _ : Fin t => μ)) (headMean μ f) +
      mean μ (fun x => normSq (piWeight (fun _ : Fin t => μ)) (headRemainder μ f x)) := by
  rw [normSq_cons_eq]
  have he : (fun p : X × (Fin t → X) => f (Fin.cons p.1 p.2)) =
      fun p => headMean μ f p.2 + headRemainder μ f p.1 p.2 := by
    funext p
    unfold headRemainder
    ring
  rw [he, normSq_prod_decomposition_right _ hμ _ _ (headRemainder_mean_zero hμ f), normSq_prod]
  rfl

theorem energy_headOutput_le {μ : X → ℝ} {ν : Y → ℝ} {K : Y → X → ℝ} {ε : ℝ}
    (hμ : Palette.IsProbabilityWeight μ) (hν : Palette.IsProbabilityWeight ν)
    (hK : WeightedChannel.Stationary μ ν K) (hε : WeightedChannel.MeanZeroBound μ ν K ε)
    {t : ℕ} (f : (Fin (t + 1) → X) → ℝ) :
    mean ν (fun y => energy μ ν K (headOutput μ K f y)) ≤
      energy μ ν K (headMean μ f) +
        ε ^ 2 * mean μ (fun x => energy μ ν K (headRemainder μ f x)) := by
  let g := headRemainder μ f
  let H : Y → (Fin t → X) → ℝ := fun y z => WeightedChannel.apply μ K (fun x => g x z) y
  have hg (z : Fin t → X) : mean μ (fun x => g x z) = 0 := headRemainder_mean_zero hμ f z
  have hH (z : Fin t → X) : mean ν (fun y => H y z) = 0 := (hK.mean_apply _).trans (hg z)
  have hout (y : Y) : headOutput μ K f y = fun z => headMean μ f z + H y z := by
    funext z
    unfold headOutput
    have he : (fun x => f (Fin.cons x z)) = fun x => headMean μ f z + g x z := by
      funext x
      dsimp [g, headRemainder]
      ring
    rw [he, WeightedChannel.apply_add, hK.apply_const]
  simp_rw [hout]
  rw [energy_mean_decomposition μ ν K hν (headMean μ f) H hH]
  exact add_le_add le_rfl (energy_external_bound K hμ.1 hν.1 hε g hg)

theorem head_open_norm_le {μ : X → ℝ} {ν : Y → ℝ} {K : Y → X → ℝ} {ε : ℝ}
    (hμ : Palette.IsProbabilityWeight μ) (hν : Palette.IsProbabilityWeight ν)
    (hK : WeightedChannel.Stationary μ ν K) (hKpos : ∀ y x, 0 ≤ K y x)
    (hε : WeightedChannel.MeanZeroBound μ ν K ε)
    {t : ℕ} (f : (Fin (t + 1) → X) → ℝ) :
    normSq (prodWeight μ (piWeight (fun _ : Fin t => ν)))
      (fun p => WeightedChannel.apply (piWeight (fun _ : Fin t => μ))
        (WeightedChannel.piKernel (fun _ : Fin t => K)) (headRemainder μ f p.1) p.2) ≤
      normSq μ (fun x => mean (piWeight (fun _ : Fin t => μ)) (headRemainder μ f x)) +
      ε ^ 2 * (mean μ (fun x => normSq (piWeight (fun _ : Fin t => μ)) (headRemainder μ f x)) -
        normSq μ (fun x => mean (piWeight (fun _ : Fin t => μ)) (headRemainder μ f x))) := by
  have hp := WeightedChannel.meanZeroBound_pi (fun _ : Fin t => hμ) (fun _ => hν)
    (fun _ => hK) (fun _ => hKpos) (fun _ => hε)
  have hpoint (x : X) := hp.normSq_apply_le_variance (isProbabilityWeight_pi (fun _ : Fin t => hμ))
    (isProbabilityWeight_pi (fun _ : Fin t => hν)) (WeightedChannel.Stationary.pi (fun _ => hK))
    (headRemainder μ f x)
  have havg := mean_mono hμ.1 hpoint
  rw [mean_add, mean_const_mul, mean_sub] at havg
  rw [normSq_prod]
  exact havg

end SingletonTransfer.TensorDerivative
