module

public import SingletonTransfer.Structure.SamplingConvergence

/-! # A prescribed-copy test excluded by high-density samples has zero mean -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.Sampling

open MeasureTheory Filter Set
open scoped Topology

universe u

/-- A bounded nonnegative test supported below a score threshold is bounded
in expectation by the actual probability of that low-score event. -/
theorem integral_test_le_low_score_probability {X : Type u} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {score test : X → ℝ} {a : ℝ}
    (hm : Measurable score) (hi : Integrable test μ)
    (hbound : ∀ x, test x ≤ 1)
    (hzero : ∀ᵐ x ∂μ, a < score x → test x = 0) :
    (∫ x, test x ∂μ) ≤ μ.real {x | score x ≤ a} := by
  let B : Set X := {x | score x ≤ a}
  have hB : MeasurableSet B := measurableSet_le hm measurable_const
  have hle : ∀ᵐ x ∂μ, test x ≤ B.indicator (fun _ => (1 : ℝ)) x := by
    filter_upwards [hzero] with x hx
    by_cases h : x ∈ B
    · simpa only [Set.indicator_of_mem h] using hbound x
    · rw [Set.indicator_of_notMem h, hx (lt_of_not_ge h)]
  have hh := integral_mono_ae hi ((integrable_const (1 : ℝ)).indicator hB) hle
  simpa only [integral_indicator hB, setIntegral_const, smul_eq_mul, mul_one] using hh

/-- On varying probability spaces, a fixed prescribed-copy mean must
vanish if high scores exclude it and the scores approach their common upper bound. -/
theorem eq_zero_of_const_test_mean_and_high_score
    (X : ℕ → Type u) [∀ j, MeasurableSpace (X j)]
    (μ : ∀ j, Measure (X j)) [∀ j, IsProbabilityMeasure (μ j)]
    (score test : ∀ j, X j → ℝ) {β a c : ℝ}
    (hm : ∀ j, Measurable (score j)) (hi : ∀ j, Integrable (score j) (μ j))
    (hupper : ∀ j, ∀ᵐ x ∂μ j, score j x ≤ β)
    (hmean : Tendsto (fun j => ∫ x, score j x ∂μ j) atTop (𝓝 β))
    (ha : a < β) (hc : 0 ≤ c)
    (htest : ∀ j, Integrable (test j) (μ j))
    (hbound : ∀ j x, test j x ≤ 1)
    (hzero : ∀ j, ∀ᵐ x ∂μ j, a < score j x → test j x = 0)
    (hconst : ∀ j, (∫ x, test j x ∂μ j) = c) : c = 0 := by
  have hlim := tendsto_measureReal_le_level_zero X μ score hm hi hupper hmean ha
  have hle (j : ℕ) : c ≤ (μ j).real {x | score j x ≤ a} := by
    rw [← hconst j]
    exact integral_test_le_low_score_probability (hm j) (htest j) (hbound j) (hzero j)
  exact le_antisymm (ge_of_tendsto' hlim hle) hc

end SingletonTransfer.Structure.Sampling
