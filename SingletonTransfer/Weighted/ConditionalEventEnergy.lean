module

public import SingletonTransfer.Weighted.ConditionalFirstEnergy

/-! # Event-restricted transfer of actual first-level energy -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.TensorDerivative

open scoped BigOperators
open WeightedKernel

universe u v

variable {X : Type u} {Y : Type v} [Fintype X] [Fintype Y]

theorem conditionalEnergy_le_first_and_higher {μ : X → ℝ} {ν : Y → ℝ}
    {K : Y → X → ℝ} {C : ℝ} (hμ : Palette.IsProbabilityWeight μ)
    (hK : WeightedChannel.Stationary μ ν K) (hpos : ∀ y x, 0 ≤ K y x)
    (hdom : ∀ y x, K y x ≤ C) {t : ℕ} (f : (Fin t → X) → ℝ) (a : Fin t → Y) :
    conditionalEnergy μ K f a ≤ 2 * C * firstEnergy (fun _ : Fin t => μ) f +
      2 * conditionalEnergy μ K (higherPart (fun _ : Fin t => μ) f) a := by
  let ω := fun i => WeightedChannel.conditionalWeight μ K (a i)
  have hω (i : Fin t) : Palette.IsProbabilityWeight (ω i) :=
    WeightedChannel.conditionalWeight_probability hμ.1 hK hpos (a i)
  have hωdom (i : Fin t) (x : X) : ω i x ≤ C * μ x := by
    have hm := mul_le_mul_of_nonneg_left (hdom (a i) x) (hμ.1 x)
    change μ x * K (a i) x ≤ C * μ x
    simpa only [mul_comm] using hm
  have hg := firstEnergy_coordinateSum_le hω hωdom (firstLevel (fun _ : Fin t => μ) f)
  have hsplit : f = fun z =>
      (firstLevelSum (fun _ : Fin t => μ) f z + higherPart (fun _ : Fin t => μ) f z) +
        mean (piWeight (fun _ : Fin t => μ)) f := by
    funext z
    unfold higherPart
    ring
  change firstEnergy ω f ≤ _
  conv_lhs => rw [hsplit]
  rw [firstEnergy_add_const hω]
  have ha := firstEnergy_add_le_two (fun i => (hω i).1)
    (firstLevelSum (fun _ : Fin t => μ) f) (higherPart (fun _ : Fin t => μ) f)
  change firstEnergy ω (firstLevelSum (fun _ : Fin t => μ) f) ≤
    C * firstEnergy (fun _ : Fin t => μ) f at hg
  change firstEnergy ω (fun z => firstLevelSum (fun _ : Fin t => μ) f z +
    higherPart (fun _ : Fin t => μ) f z) ≤
      2 * C * firstEnergy (fun _ : Fin t => μ) f +
        2 * firstEnergy ω (higherPart (fun _ : Fin t => μ) f)
  nlinarith only [ha, hg]

/-- The event may depend arbitrarily on every channel output. Its mass
multiplies the original first-level term; the residual term remains
dimension-free. -/
theorem event_conditionalEnergy_le {μ : X → ℝ} {ν : Y → ℝ}
    {K : Y → X → ℝ} {ε C : ℝ}
    (hμ : Palette.IsProbabilityWeight μ) (hν : Palette.IsProbabilityWeight ν)
    (hK : WeightedChannel.Stationary μ ν K) (hpos : ∀ y x, 0 ≤ K y x)
    (hε : WeightedChannel.MeanZeroBound μ ν K ε) (hsmall : 2 * ε ^ 2 ≤ 1)
    (hdom : ∀ y x, K y x ≤ C) {t : ℕ} (f : (Fin t → X) → ℝ)
    (B : Finset (Fin t → Y)) :
    mean (piWeight (fun _ : Fin t => ν))
      (fun a => indicator B a * conditionalEnergy μ K f a) ≤
      2 * C * mass (piWeight (fun _ : Fin t => ν)) B * firstEnergy (fun _ : Fin t => μ) f +
        4 * ε ^ 2 * normSq (piWeight (fun _ : Fin t => μ)) f := by
  classical
  let H := higherPart (fun _ : Fin t => μ) f
  let W := firstEnergy (fun _ : Fin t => μ) f
  let β := piWeight (fun _ : Fin t => ν)
  have hβ : Palette.IsProbabilityWeight β := isProbabilityWeight_pi (fun _ => hν)
  have hI (a : Fin t → Y) : 0 ≤ indicator B a := by
    by_cases ha : a ∈ B <;> simp [indicator, ha]
  have hpoint (a : Fin t → Y) := mul_le_mul_of_nonneg_left
    (conditionalEnergy_le_first_and_higher hμ hK hpos hdom f a) (hI a)
  have havg := mean_mono hβ.1 hpoint
  change mean β (fun a => indicator B a * conditionalEnergy μ K f a) ≤
    mean β (fun a => indicator B a * (2 * C * W + 2 * conditionalEnergy μ K H a)) at havg
  have hexpand (a : Fin t → Y) : indicator B a * (2 * C * W + 2 * conditionalEnergy μ K H a) =
      (2 * C * W) * indicator B a + 2 * (indicator B a * conditionalEnergy μ K H a) := by ring
  simp_rw [hexpand] at havg
  rw [mean_add, mean_const_mul, mean_const_mul, mean_indicator] at havg
  have hdrop : mean β (fun a => indicator B a * conditionalEnergy μ K H a) ≤
      mean β (conditionalEnergy μ K H) := by
    apply mean_mono hβ.1
    intro a
    by_cases ha : a ∈ B
    · simp [indicator, ha]
    · have hnonneg := firstEnergy_nonneg
        (fun i x => mul_nonneg (hμ.1 x) (hpos (a i) x)) H
      rw [show indicator B a = 0 by simp [indicator, ha], zero_mul]
      exact hnonneg
  have hres := (mean_conditionalEnergy_le hμ.1 hν hK hpos H).trans
    (energy_higherPart_le hμ hν hK hpos hε hsmall f)
  have hdecomp := normSq_firstLevel_decomposition (fun _ : Fin t => hμ) f
  have hfirst := normSq_nonneg (isProbabilityWeight_pi (fun _ : Fin t => hμ)).1
    (firstLevelSum (fun _ : Fin t => μ) f)
  have hH : normSq (piWeight (fun _ : Fin t => μ)) H ≤
      normSq (piWeight (fun _ : Fin t => μ)) f := by
    dsimp [H]
    linarith [sq_nonneg (mean (piWeight (fun _ : Fin t => μ)) f)]
  have hHscaled := mul_le_mul_of_nonneg_left hH (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (sq_nonneg ε))
  change mean β (fun a => indicator B a * conditionalEnergy μ K f a) ≤
    2 * C * mass β B * W + 4 * ε ^ 2 * normSq (piWeight (fun _ : Fin t => μ)) f
  change mean β (conditionalEnergy μ K H) ≤
    2 * ε ^ 2 * normSq (piWeight (fun _ : Fin t => μ)) H at hres
  nlinarith only [havg, hdrop, hres, hHscaled]

end SingletonTransfer.TensorDerivative
