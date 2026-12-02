module

public import SingletonTransfer.Weighted.TensorHeadCoordinates

/-!
# Dimension-free bounds for the actual finite tensor derivative

The sum of all open-coordinate energies is at most the input variance. If
the input has zero coordinate averages, it is at most twice the squared
channel contraction times the input squared norm. All energies are finite
sums of the concrete recursively defined derivative.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.TensorDerivative

open scoped BigOperators
open WeightedKernel

universe u v

variable {X : Type u} {Y : Type v} [Fintype X] [Fintype Y]

theorem energy_le_variance {μ : X → ℝ} {ν : Y → ℝ} {K : Y → X → ℝ} {ε : ℝ}
    (hμ : Palette.IsProbabilityWeight μ) (hν : Palette.IsProbabilityWeight ν)
    (hK : WeightedChannel.Stationary μ ν K) (hKpos : ∀ y x, 0 ≤ K y x)
    (hε : WeightedChannel.MeanZeroBound μ ν K ε) (hsmall : 2 * ε ^ 2 ≤ 1)
    {t : ℕ} (f : (Fin t → X) → ℝ) :
    energy μ ν K f ≤ normSq (piWeight (fun _ : Fin t => μ)) f -
      (mean (piWeight (fun _ : Fin t => μ)) f) ^ 2 := by
  induction t with
  | zero =>
    rw [energy_zero]
    exact WeightedChannel.variance_nonneg (isProbabilityWeight_pi (fun _ => hμ)) f
  | succ t ih =>
    let ω := piWeight (fun _ : Fin t => μ)
    let A := normSq ω (headMean μ f)
    let B := mean μ (fun x => normSq ω (headRemainder μ f x))
    let C := normSq μ (fun x => mean ω (headRemainder μ f x))
    let m := mean ω (headMean μ f)
    have hA : energy μ ν K (headMean μ f) ≤ A - m ^ 2 := ih _
    have hB : mean μ (fun x => energy μ ν K (headRemainder μ f x)) ≤ B - C := by
      have havg := mean_mono hμ.1 (fun x => ih (headRemainder μ f x))
      rw [mean_sub] at havg
      exact havg
    have hBC : 0 ≤ B - C := by
      have havg := mean_nonneg hμ.1 (fun x =>
        WeightedChannel.variance_nonneg (isProbabilityWeight_pi (fun _ : Fin t => hμ))
          (headRemainder μ f x))
      rw [mean_sub] at havg
      exact havg
    have hout := energy_headOutput_le hμ hν hK hε f
    have hhead := head_open_norm_le hμ hν hK hKpos hε f
    have hsum := add_le_add hhead hout
    rw [← energy_succ] at hsum
    change energy μ ν K f ≤ C + ε ^ 2 * (B - C) +
      (energy μ ν K (headMean μ f) +
        ε ^ 2 * mean μ (fun x => energy μ ν K (headRemainder μ f x))) at hsum
    have hBscaled := mul_le_mul_of_nonneg_left hB (sq_nonneg ε)
    have hnumeric := mul_nonneg (sub_nonneg.mpr hsmall) hBC
    rw [normSq_head_decomposition hμ, ← mean_headMean μ]
    change energy μ ν K f ≤ A + B - m ^ 2
    nlinarith

/-- The higher part gains a full squared contraction, independently of the
number of product coordinates. -/
theorem energy_higher_le {μ : X → ℝ} {ν : Y → ℝ} {K : Y → X → ℝ} {ε : ℝ}
    (hμ : Palette.IsProbabilityWeight μ) (hν : Palette.IsProbabilityWeight ν)
    (hK : WeightedChannel.Stationary μ ν K) (hKpos : ∀ y x, 0 ≤ K y x)
    (hε : WeightedChannel.MeanZeroBound μ ν K ε) (hsmall : 2 * ε ^ 2 ≤ 1)
    {t : ℕ} (f : (Fin t → X) → ℝ)
    (hf : mean (piWeight (fun _ : Fin t => μ)) f = 0)
    (hcoord : ∀ i a, coordinateMean (fun _ : Fin t => μ) f i a = 0) :
    energy μ ν K f ≤ 2 * ε ^ 2 * normSq (piWeight (fun _ : Fin t => μ)) f := by
  induction t with
  | zero =>
    rw [energy_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg ε))
      (normSq_nonneg (isProbabilityWeight_pi (fun _ => hμ)).1 f)
  | succ t ih =>
    let ω := piWeight (fun _ : Fin t => μ)
    let A := normSq ω (headMean μ f)
    let B := mean μ (fun x => normSq ω (headRemainder μ f x))
    have hm : mean ω (headMean μ f) = 0 := (mean_headMean μ f).trans hf
    have hc (i : Fin t) (a : X) : coordinateMean (fun _ : Fin t => μ) (headMean μ f) i a = 0 :=
      (coordinateMean_headMean μ f i a).trans (hcoord i.succ a)
    have hA : energy μ ν K (headMean μ f) ≤ 2 * ε ^ 2 * A := ih _ hm hc
    have hg (x : X) : mean ω (headRemainder μ f x) = 0 := by
      rw [mean_headRemainder hμ, firstLevel, hcoord, hf, sub_self]
    have hC : normSq μ (fun x => mean ω (headRemainder μ f x)) = 0 := by
      simp only [hg, normSq, zero_pow (by decide : 2 ≠ 0), mul_zero, Finset.sum_const_zero]
    have hB : mean μ (fun x => energy μ ν K (headRemainder μ f x)) ≤ B := by
      have havg := mean_mono hμ.1 (fun x =>
        energy_le_variance hμ hν hK hKpos hε hsmall (headRemainder μ f x))
      change mean μ (fun x => energy μ ν K (headRemainder μ f x)) ≤
        mean μ (fun x => normSq ω (headRemainder μ f x) -
          (mean ω (headRemainder μ f x)) ^ 2) at havg
      simpa only [hg, zero_pow (by decide : 2 ≠ 0), sub_zero] using havg
    have hout := energy_headOutput_le hμ hν hK hε f
    have hhead := head_open_norm_le hμ hν hK hKpos hε f
    have hsum := add_le_add hhead hout
    rw [← energy_succ] at hsum
    change energy μ ν K f ≤
      normSq μ (fun x => mean ω (headRemainder μ f x)) +
        ε ^ 2 * (B - normSq μ (fun x => mean ω (headRemainder μ f x))) +
      (energy μ ν K (headMean μ f) +
        ε ^ 2 * mean μ (fun x => energy μ ν K (headRemainder μ f x))) at hsum
    rw [hC] at hsum
    have hBscaled := mul_le_mul_of_nonneg_left hB (sq_nonneg ε)
    rw [normSq_head_decomposition hμ]
    change energy μ ν K f ≤ 2 * ε ^ 2 * (A + B)
    nlinarith

theorem energy_higherPart_le {μ : X → ℝ} {ν : Y → ℝ} {K : Y → X → ℝ} {ε : ℝ}
    (hμ : Palette.IsProbabilityWeight μ) (hν : Palette.IsProbabilityWeight ν)
    (hK : WeightedChannel.Stationary μ ν K) (hKpos : ∀ y x, 0 ≤ K y x)
    (hε : WeightedChannel.MeanZeroBound μ ν K ε) (hsmall : 2 * ε ^ 2 ≤ 1)
    {t : ℕ} (f : (Fin t → X) → ℝ) :
    energy μ ν K (higherPart (fun _ : Fin t => μ) f) ≤
      2 * ε ^ 2 * normSq (piWeight (fun _ : Fin t => μ)) (higherPart (fun _ => μ) f) :=
  energy_higher_le hμ hν hK hKpos hε hsmall _
    (mean_higherPart (fun _ => hμ) f) (coordinateMean_higherPart (fun _ => hμ) f)

end SingletonTransfer.TensorDerivative
