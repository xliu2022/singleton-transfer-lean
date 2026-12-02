module

public import SingletonTransfer.Probability.FiniteBoundedDifferences
public import SingletonTransfer.Density.SamplingCounting
public import SingletonTransfer.Weighted.EmpiricalSampling

/-!
# Uniform finite sampling for reduced-graph contraction

The averages are finite sums. A sample is a function on its labelled positions,
so repeated vertices are allowed and are counted with their multiplicities.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Reduced.Sampling

open scoped BigOperators
open WeightedKernel

attribute [local instance] Classical.propDecidable

universe u v w

variable {V : Type u} [Fintype V]

/-- The average over a finite type, with the usual zero convention if it is empty. -/
def average (f : V → ℝ) : ℝ := (∑ v, f v) / Fintype.card V

/-- The uniform weight on a finite type. -/
def uniformWeight (V : Type u) [Fintype V] : V → ℝ :=
  fun _ => 1 / (Fintype.card V : ℝ)

theorem isProbabilityWeight_uniformWeight [Nonempty V] :
    Palette.IsProbabilityWeight (uniformWeight V) := by
  constructor
  · intro v
    exact div_nonneg zero_le_one (Nat.cast_nonneg _)
  · have hn : (Fintype.card V : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp [uniformWeight, hn]

theorem average_eq_mean (f : V → ℝ) :
    average f = mean (uniformWeight V) f := by
  simp only [average, mean, uniformWeight, ← Finset.mul_sum]
  ring

theorem average_nonneg {f : V → ℝ} (hf : ∀ v, 0 ≤ f v) :
    0 ≤ average f :=
  div_nonneg (Finset.sum_nonneg fun v _ => hf v) (Nat.cast_nonneg _)

theorem average_mono {f g : V → ℝ} (h : ∀ v, f v ≤ g v) :
    average f ≤ average g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun v _ => h v)
    (Nat.cast_nonneg _)

theorem average_const [Nonempty V] (a : ℝ) :
    average (fun _ : V => a) = a := by
  rw [average_eq_mean, mean_const isProbabilityWeight_uniformWeight]

theorem average_add (f g : V → ℝ) :
    average (fun v => f v + g v) = average f + average g := by
  simp only [average, Finset.sum_add_distrib, add_div]

theorem average_sub (f g : V → ℝ) :
    average (fun v => f v - g v) = average f - average g := by
  simp only [average, Finset.sum_sub_distrib, sub_div]

theorem average_le_one [Nonempty V] {f : V → ℝ} (hf : ∀ v, f v ≤ 1) :
    average f ≤ 1 := by
  simpa only [average_const] using average_mono hf

/-- Product sampling preserves the average of a function at each position. -/
theorem sample_average_expectation {I : Type v} [Fintype I] [DecidableEq I] [Nonempty I]
    [Nonempty V] (f : V → ℝ) :
    (∑ x : I → V, average (f ∘ x) * ∏ i, uniformWeight V (x i)) = average f := by
  classical
  have he : mean (piWeight (fun _ : I => uniformWeight V))
      (fun x => average (f ∘ x)) = average f := by
    change mean (piWeight (fun _ : I => uniformWeight V))
      (fun x => (∑ i, f (x i)) * (Fintype.card I : ℝ)⁻¹) = _
    rw [mean_mul_const, mean_sum]
    simp_rw [mean_coordinate_lift (fun _ => isProbabilityWeight_uniformWeight)]
    have hn : (Fintype.card I : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp only [← average_eq_mean, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  simpa only [mean, piWeight, mul_comm] using he

omit [Fintype V] in
/-- Changing one sample coordinate changes its average by at most one over
the number of positions. -/
theorem sample_average_update_bound {I : Type v} [Fintype I] [DecidableEq I]
    (f : V → ℝ) (hf : ∀ v, f v ∈ Set.Icc (0 : ℝ) 1)
    (i : I) (x : I → V) (a : V) :
    |average (f ∘ x) - average (f ∘ Function.update x i a)| ≤
      1 / (Fintype.card I : ℝ) := by
  classical
  have hs : (∑ j, (f (x j) - f (Function.update x i a j))) = f (x i) - f a := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Function.update_of_ne hji]
    · simp
  have habs : |f (x i) - f a| ≤ 1 :=
    abs_le.mpr ⟨by linarith [(hf (x i)).1, (hf a).2],
      by linarith [(hf (x i)).2, (hf a).1]⟩
  simp only [average, Function.comp_apply, ← sub_div, ← Finset.sum_sub_distrib,
    hs, abs_div, abs_of_nonneg (Nat.cast_nonneg (Fintype.card I) : (0 : ℝ) ≤ _)]
  exact div_le_div_of_nonneg_right habs (Nat.cast_nonneg _)

/-- Under uniform independent sampling the event weight is its cardinality
divided by the number of samples. -/
theorem sample_event_weight_eq_finiteProb {I : Type v} [Fintype I] [DecidableEq I]
    (P : (I → V) → Prop) [DecidablePred P] :
    (∑ x : I → V, if P x then ∏ i, uniformWeight V (x i) else 0) =
      SamplingProbability.finiteProb P := by
  classical
  simp only [uniformWeight, Finset.prod_const, Finset.card_univ,
    ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    SamplingProbability.finiteProb, Fintype.card_fun, Nat.cast_pow,
    div_pow, one_pow, mul_one_div]

/-- Hoeffding's lower tail for a uniformly sampled finite list of values in
`[0,1]`, expressed as an exact finite fraction. -/
theorem sample_lower_tail_le [Nonempty V] (f : V → ℝ)
    (hf : ∀ v, f v ∈ Set.Icc (0 : ℝ) 1) {t : ℕ} (ht : 0 < t)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    SamplingProbability.finiteProb
      (fun x : Fin t → V => average (f ∘ x) ≤ average f - δ) ≤
      Real.exp (-2 * δ ^ 2 * t) := by
  classical
  let : NeZero t := ⟨Nat.ne_of_gt ht⟩
  have htR : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt ht)
  have hbudget : (t : ℝ) * ∑ _ : Fin t, (1 / (t : ℝ)) ^ 2 ≤ 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    apply le_of_eq
    field_simp
  have htail := Probability.bounded_differences_lower_tail_weighted
    (uniformWeight V) isProbabilityWeight_uniformWeight
    (fun x : Fin t → V => average (f ∘ x)) (fun _ => 1 / (t : ℝ))
    (by
      intro i x a
      simpa only [Fintype.card_fin] using sample_average_update_bound f hf i x a)
    δ t hδ hbudget
  rw [sample_average_expectation (I := Fin t) f] at htail
  have he (x : Fin t → V) :
      average (f ∘ x) - average f ≤ -δ ↔ average (f ∘ x) ≤ average f - δ := by
    constructor <;> intro h <;> linarith
  simp only [he] at htail
  rw [sample_event_weight_eq_finiteProb] at htail
  exact htail

/-- The union bound for all sampling inequalities in a finite profile family. -/
theorem bad_sample_fraction_le {A : Type w} [Fintype A] [Nonempty V]
    (f : A → V → ℝ) (hf : ∀ a v, f a v ∈ Set.Icc (0 : ℝ) 1)
    {t : ℕ} (ht : 0 < t) {δ : ℝ} (hδ : 0 ≤ δ) :
    SamplingProbability.finiteProb (fun x : Fin t → V =>
      ∃ a, average (f a ∘ x) ≤ average (f a) - δ) ≤
      (Fintype.card A : ℝ) * Real.exp (-2 * δ ^ 2 * t) := by
  classical
  calc
    _ ≤ ∑ a : A, SamplingProbability.finiteProb
        (fun x : Fin t → V => average (f a ∘ x) ≤ average (f a) - δ) :=
      SamplingProbability.finiteProb_exists_le _
    _ ≤ ∑ _ : A, Real.exp (-2 * δ ^ 2 * t) :=
      Finset.sum_le_sum fun a _ => sample_lower_tail_le (f a) (hf a) ht hδ
    _ = _ := by simp

/-- The profile union estimate as a count of labelled samples. -/
theorem bad_sample_card_le {A : Type w} [Fintype A] [Nonempty V]
    (f : A → V → ℝ) (hf : ∀ a v, f a v ∈ Set.Icc (0 : ℝ) 1)
    {t : ℕ} (ht : 0 < t) {δ : ℝ} (hδ : 0 ≤ δ) :
    ((Finset.univ.filter (fun x : Fin t → V =>
      ∃ a, average (f a ∘ x) ≤ average (f a) - δ)).card : ℝ) ≤
      (Fintype.card A : ℝ) * Real.exp (-2 * δ ^ 2 * t) *
        (Fintype.card V : ℝ) ^ t := by
  have h := bad_sample_fraction_le f hf ht hδ
  have hn : (0 : ℝ) < Fintype.card (Fin t → V) := Nat.cast_pos.mpr Fintype.card_pos
  have h' := (div_le_iff₀ hn).mp h
  simpa only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] using h'

end SingletonTransfer.Reduced.Sampling
