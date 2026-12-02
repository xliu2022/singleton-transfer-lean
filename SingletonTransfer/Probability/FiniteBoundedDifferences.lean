module

public import SingletonTransfer.Probability.WeightedMeasure
public import SingletonTransfer.Probability.BoundedDifferences

/-!
# Bounded differences for finite probability weights

These statements use only finite sums. The proof equips the finite colour
set with its discrete measurable space, applies product-measure concentration,
and rewrites both expectation and event probability as their defining sums.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Probability

open MeasureTheory
open scoped BigOperators

universe u v w
variable {I : Type u} {C : Type v} [Fintype I] [DecidableEq I] [Fintype C]

/-- The lower-tail bounded-differences inequality with its actual finite
weighted mean and finite weighted event mass. -/
theorem bounded_differences_lower_tail_weighted (w : C → ℝ)
    (hw : Palette.IsProbabilityWeight w) (f : (I → C) → ℝ) (c : I → ℝ)
    (hchange : ∀ i x a, |f x - f (Function.update x i a)| ≤ c i)
    (ε t : ℝ) (hε : 0 ≤ ε) (ht : t * ∑ i, (c i) ^ 2 ≤ 1) :
    (∑ x, if f x - (∑ y, f y * ∏ i, w (y i)) ≤ -ε
      then ∏ i, w (x i) else 0) ≤ Real.exp (-2 * ε ^ 2 * t) := by
  classical
  let : MeasurableSpace C := ⊤
  let : Nonempty C := nonempty_of_isProbabilityMeasure (ofWeight w hw)
  have htail := bounded_differences_lower_tail_pi (ofWeight w hw) f c
    (measurable_of_finite f) hchange ε t hε ht
  change (productWeight I w hw).real
    {x | f x - ∫ y, f y ∂productWeight I w hw ≤ -ε} ≤ _ at htail
  rw [integral_productWeight, real_productWeight] at htail
  exact htail

/-- The corresponding finite weighted upper-tail inequality. -/
theorem bounded_differences_upper_tail_weighted (w : C → ℝ)
    (hw : Palette.IsProbabilityWeight w) (f : (I → C) → ℝ) (c : I → ℝ)
    (hchange : ∀ i x a, |f x - f (Function.update x i a)| ≤ c i)
    (ε t : ℝ) (hε : 0 ≤ ε) (ht : t * ∑ i, (c i) ^ 2 ≤ 1) :
    (∑ x, if ε ≤ f x - (∑ y, f y * ∏ i, w (y i))
      then ∏ i, w (x i) else 0) ≤ Real.exp (-2 * ε ^ 2 * t) := by
  classical
  let : MeasurableSpace C := ⊤
  let : Nonempty C := nonempty_of_isProbabilityMeasure (ofWeight w hw)
  have htail := bounded_differences_upper_tail_pi (ofWeight w hw) f c
    (measurable_of_finite f) hchange ε t hε ht
  change (productWeight I w hw).real
    {x | ε ≤ f x - ∫ y, f y ∂productWeight I w hw} ≤ _ at htail
  rw [integral_productWeight, real_productWeight] at htail
  exact htail

open Classical in
/-- If the sum of the uniform finite event bounds is less than one, one
sample avoids all the events. -/
theorem exists_forall_of_weighted_tail_lt_one {A : Type w} [Fintype A]
    (w : C → ℝ) (hw : Palette.IsProbabilityWeight w) (bad : A → Set (I → C))
    {p : ℝ}
    (hbad : ∀ a, (∑ x, if x ∈ bad a then ∏ i, w (x i) else 0) ≤ p)
    (hp : (Fintype.card A : ℝ) * p < 1) : ∃ x, ∀ a, x ∉ bad a := by
  classical
  let : MeasurableSpace C := ⊤
  apply exists_forall_of_card_mul_tail_lt_one (μ := productWeight I w hw) bad
    (p := p)
  · intro a
    rw [real_productWeight]
    exact hbad a
  · exact hp

/-- Simultaneous lower bounds for a finite family of functions with a common
coordinate influence budget. -/
theorem exists_forall_above_mean_sub_of_bounded_differences {A : Type w} [Fintype A]
    (w : C → ℝ) (hw : Palette.IsProbabilityWeight w)
    (f : A → (I → C) → ℝ) (c : I → ℝ)
    (hchange : ∀ a i x b, |f a x - f a (Function.update x i b)| ≤ c i)
    (ε t : ℝ) (hε : 0 ≤ ε) (ht : t * ∑ i, (c i) ^ 2 ≤ 1)
    (hp : (Fintype.card A : ℝ) * Real.exp (-2 * ε ^ 2 * t) < 1) :
    ∃ x, ∀ a, (∑ y, f a y * ∏ i, w (y i)) - ε < f a x := by
  classical
  let bad (a : A) : Set (I → C) :=
    {x | f a x - (∑ y, f a y * ∏ i, w (y i)) ≤ -ε}
  have hbad (a : A) :
      (∑ x, if x ∈ bad a then ∏ i, w (x i) else 0) ≤
        Real.exp (-2 * ε ^ 2 * t) :=
    bounded_differences_lower_tail_weighted w hw (f a) c (hchange a) ε t hε ht
  obtain ⟨x, hx⟩ := exists_forall_of_weighted_tail_lt_one w hw bad hbad hp
  refine ⟨x, fun a => ?_⟩
  have ha := hx a
  change ¬(f a x - (∑ y, f a y * ∏ i, w (y i)) ≤ -ε) at ha
  linarith

end SingletonTransfer.Probability
