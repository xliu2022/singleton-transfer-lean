module

public import SingletonTransfer.Probability.McDiarmid

/-!
# Bounded differences for a finite product measure

This is the direct product-space interface used for random face colourings.
The coordinate functions are the actual projections, so their independence
is supplied by the finite product measure rather than by a caller premise.
-/

@[expose] public section

namespace SingletonTransfer.Probability

open MeasureTheory ProbabilityTheory

universe u v
variable {I : Type u} {C : Type v} [Fintype I] [DecidableEq I]
  [MeasurableSpace C] [Nonempty C]

/-- Lower-tail bounded-differences concentration on the actual product
probability measure. The reciprocal variance budget may include zero. -/
theorem bounded_differences_lower_tail_pi (ν : Measure C) [IsProbabilityMeasure ν]
    (f : (I → C) → ℝ) (c : I → ℝ) (hf : Measurable f)
    (hchange : ∀ i x a, |f x - f (Function.update x i a)| ≤ c i)
    (ε t : ℝ) (hε : 0 ≤ ε) (ht : t * ∑ i, (c i) ^ 2 ≤ 1) :
    (Measure.pi fun _ : I => ν).real
      {x | f x - ∫ y, f y ∂(Measure.pi fun _ : I => ν) ≤ -ε} ≤
        Real.exp (-2 * ε ^ 2 * t) := by
  convert
    (mcdiarmid_inequality_neg' (μ := ν) (X' := id) measurable_id
      hchange hf hε ht) using 1
  simp only [Function.id_comp, measureReal_def]
  rfl

/-- Upper-tail bounded-differences concentration on the same product. -/
theorem bounded_differences_upper_tail_pi (ν : Measure C) [IsProbabilityMeasure ν]
    (f : (I → C) → ℝ) (c : I → ℝ) (hf : Measurable f)
    (hchange : ∀ i x a, |f x - f (Function.update x i a)| ≤ c i)
    (ε t : ℝ) (hε : 0 ≤ ε) (ht : t * ∑ i, (c i) ^ 2 ≤ 1) :
    (Measure.pi fun _ : I => ν).real
      {x | ε ≤ f x - ∫ y, f y ∂(Measure.pi fun _ : I => ν)} ≤
        Real.exp (-2 * ε ^ 2 * t) := by
  convert
    (mcdiarmid_inequality_pos' (μ := ν) (X' := id) measurable_id
      hchange hf hε ht) using 1
  simp only [Function.id_comp, measureReal_def]
  rfl

end SingletonTransfer.Probability
