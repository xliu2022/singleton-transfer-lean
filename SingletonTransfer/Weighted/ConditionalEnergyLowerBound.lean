module

public import SingletonTransfer.Weighted.ConditionalEventEnergy
public import SingletonTransfer.Weighted.EventMoments
public import SingletonTransfer.Weighted.HypergraphSectionEnergyNumeric

/-! # Transferring actual conditional spectral bounds to the original first level -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.TensorDerivative

open scoped BigOperators
open WeightedKernel

universe u v

variable {X : Type u} {Y : Type v} [Fintype X] [Fintype Y]

theorem firstEnergy_lower_of_conditional {μ : X → ℝ} {ν : Y → ℝ}
    {K : Y → X → ℝ} {ε ρ : ℝ}
    (hμ : Palette.IsProbabilityWeight μ) (hν : Palette.IsProbabilityWeight ν)
    (hK : WeightedChannel.Stationary μ ν K) (hpos : ∀ y x, 0 ≤ K y x)
    (hε : WeightedChannel.MeanZeroBound μ ν K ε)
    (hdom : ∀ y x, K y x ≤ 2) (hρ : 0 < ρ) (hρsmall : ρ ≤ 1 / 4)
    {t : ℕ} (U : Finset (Fin t → X)) (B : Finset (Fin t → Y))
    (hP : 0 < mass (piWeight (fun _ : Fin t => ν)) B)
    (hlarge : 1024 * ρ ^ 2 ≤ mass (piWeight (fun _ : Fin t => μ)) U)
    (herror : 64 * ε ^ 2 ≤ mass (piWeight (fun _ : Fin t => μ)) U *
      mass (piWeight (fun _ : Fin t => ν)) B)
    (hspectral : ∀ a ∈ B,
      (WeightedChannel.apply (piWeight (fun _ : Fin t => μ))
        (WeightedChannel.piKernel (fun _ : Fin t => K)) (indicator U) a) ^ 2 ≤
      ρ * conditionalEnergy μ K (indicator U) a + ρ ^ 2 *
        WeightedChannel.apply (piWeight (fun _ : Fin t => μ))
          (WeightedChannel.piKernel (fun _ : Fin t => K)) (indicator U) a) :
    (mass (piWeight (fun _ : Fin t => μ)) U) ^ 2 ≤
      8 * ρ * firstEnergy (fun _ : Fin t => μ) (indicator U) := by
  classical
  let α := piWeight (fun _ : Fin t => μ)
  let β := piWeight (fun _ : Fin t => ν)
  let T := WeightedChannel.piKernel (fun _ : Fin t => K)
  let f := indicator U
  let g := WeightedChannel.apply α T f
  let s := mass α U
  let P := mass β B
  have hα : Palette.IsProbabilityWeight α := isProbabilityWeight_pi (fun _ => hμ)
  have hβ : Palette.IsProbabilityWeight β := isProbabilityWeight_pi (fun _ => hν)
  have hs : 0 < s := lt_of_lt_of_le (by positivity) hlarge
  have hs1 : s ≤ 1 := mass_le_one hα U
  have hP1 : P ≤ 1 := mass_le_one hβ B
  have hP0 : 0 ≤ P := mass_nonneg hβ.1 B
  have hsP1 : s * P ≤ 1 := by nlinarith
  have hsmall : 2 * ε ^ 2 ≤ 1 := by
    change 64 * ε ^ 2 ≤ s * P at herror
    nlinarith [sq_nonneg ε]
  have hf0 (x : Fin t → X) : 0 ≤ f x := by
    by_cases hx : x ∈ U <;> simp [f, indicator, hx]
  have hf1 (x : Fin t → X) : f x ≤ 1 := by
    by_cases hx : x ∈ U <;> simp [f, indicator, hx]
  have hproduct := WeightedChannel.meanZeroBound_pi (fun _ : Fin t => hμ)
    (fun _ => hν) (fun _ => hK) (fun _ => hpos) (fun _ => hε)
  have hstat := WeightedChannel.Stationary.pi (fun _ : Fin t => hK)
  have hd := hproduct.event_deviation_sq_le hα hβ.1 hstat f hf0 hf1 B
  have hdeviation : (eventMean β B g - s * P) ^ 2 ≤ ε ^ 2 * s * P := by
    rw [← eventMean_eq_inner, eventMean_sub_const] at hd
    have hm : mean α f = s := mean_indicator α U
    change (eventMean β B g - mean α f * P) ^ 2 ≤ P * (ε ^ 2 * mean α f) at hd
    rw [hm] at hd
    nlinarith only [hd]
  have hsecond := eventMean_sq_le hβ.1 B g
  have hspec := eventMean_mono hβ.1 B hspectral
  rw [eventMean_add, eventMean_const_mul, eventMean_const_mul] at hspec
  have hupper := event_conditionalEnergy_le hμ hν hK hpos hε hsmall hdom f B
  have hnorm : normSq α f = s := by
    change mean α (fun x => (indicator U x) ^ 2) = s
    simp_rw [indicator_sq]
    exact mean_indicator α U
  change eventMean β B (conditionalEnergy μ K f) ≤
    2 * 2 * P * firstEnergy (fun _ : Fin t => μ) f + 4 * ε ^ 2 * normSq α f at hupper
  rw [hnorm] at hupper
  have hupper' : eventMean β B (conditionalEnergy μ K f) ≤
      4 * P * firstEnergy (fun _ : Fin t => μ) f + 4 * ε ^ 2 * s := by
    nlinarith only [hupper]
  exact event_firstEnergy_numeric hs hP hρ hρsmall hlarge herror
    hdeviation hsecond hspec hupper'

end SingletonTransfer.TensorDerivative
