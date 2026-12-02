module

public import SingletonTransfer.Reduced.SamplingProducts
public import SingletonTransfer.Density.SamplingUnion

/-!
# Simultaneous conditional sampling estimates

A finite family of conditional degree functions may have arbitrarily many
colors. Averaging Hoeffding's bound over those colors and applying the finite
Markov inequality bounds the fraction of samples that create too many new
bad colors. The estimate depends on the number of profiles, not on class
cardinalities.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Reduced.Sampling

open scoped BigOperators
open WeightedKernel SamplingProbability

universe u v w
variable {V : Type u} {C : Type v} [Fintype V] [Fintype C]

attribute [local instance] Classical.propDecidable

theorem finiteProb_eq_average_indicator (P : V → Prop) [DecidablePred P] :
    finiteProb P = average (fun x => if P x then (1 : ℝ) else 0) := by
  simp only [finiteProb, average, Finset.card_filter, Nat.cast_sum, Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero]

theorem average_swap (f : V → C → ℝ) :
    average (fun v => average (f v)) = average (fun c => average (fun v => f v c)) := by
  simp only [average_eq_mean]
  exact mean_swap _ _ _

theorem finiteProb_ge_le_average_div (f : V → ℝ) (hf : ∀ x, 0 ≤ f x)
    {η : ℝ} (hη : 0 < η) : finiteProb (fun x => η ≤ f x) ≤ average f / η := by
  have hp (x : V) : η * (if η ≤ f x then (1 : ℝ) else 0) ≤ f x := by
    split_ifs with h
    · simpa only [mul_one] using h
    · simpa only [mul_zero] using hf x
  have h := average_mono hp
  have he : average (fun x => η * (if η ≤ f x then (1 : ℝ) else 0)) =
      η * finiteProb (fun x => η ≤ f x) := by
    rw [finiteProb_eq_average_indicator]
    simp only [average, ← Finset.mul_sum]
    ring
  rw [he] at h
  exact (le_div_iff₀ hη).mpr (by simpa only [mul_comm] using h)

/-- The expected fraction of colors with a downward sampling deviation is
bounded by the same single-color Hoeffding tail. -/
theorem average_bad_color_fraction_le [Nonempty V] [Nonempty C]
    (f : C → V → ℝ) (hf : ∀ c v, f c v ∈ Set.Icc (0 : ℝ) 1)
    {t : ℕ} (ht : 0 < t) {δ : ℝ} (hδ : 0 ≤ δ) :
    average (fun σ : Fin t → V => finiteProb (fun c =>
      average (f c ∘ σ) ≤ average (f c) - δ)) ≤ Real.exp (-2 * δ ^ 2 * t) := by
  simp_rw [finiteProb_eq_average_indicator]
  rw [average_swap]
  have hp (c : C) : average (fun σ : Fin t → V =>
      if average (f c ∘ σ) ≤ average (f c) - δ then (1 : ℝ) else 0) ≤
        Real.exp (-2 * δ ^ 2 * t) := by
    rw [← finiteProb_eq_average_indicator]
    exact sample_lower_tail_le (f c) (hf c) ht hδ
  exact (average_mono hp).trans_eq (average_const _)

/-- Most samples create at most `η` additional exceptional colors. -/
theorem bad_color_fraction_tail_le [Nonempty V] [Nonempty C]
    (f : C → V → ℝ) (hf : ∀ c v, f c v ∈ Set.Icc (0 : ℝ) 1)
    {t : ℕ} (ht : 0 < t) {δ η : ℝ} (hδ : 0 ≤ δ) (hη : 0 < η) :
    finiteProb (fun σ : Fin t → V => η ≤ finiteProb (fun c =>
      average (f c ∘ σ) ≤ average (f c) - δ)) ≤
        Real.exp (-2 * δ ^ 2 * t) / η := by
  exact (finiteProb_ge_le_average_div _ (fun _ => finiteProb_nonneg _) hη).trans
    (div_le_div_of_nonneg_right (average_bad_color_fraction_le f hf ht hδ) hη.le)

/-- Bad original colors and genuinely new deviations account for every
bad sampled conditional degree. -/
theorem bad_color_fraction_after_sample {t : ℕ} (f : C → V → ℝ) (σ : Fin t → V)
    {d δ : ℝ} :
    finiteProb (fun c => average (f c ∘ σ) < d - δ) ≤
      finiteProb (fun c => average (f c) < d) +
        finiteProb (fun c => average (f c ∘ σ) ≤ average (f c) - δ) := by
  apply le_trans (finiteProb_mono (fun c hc => ?_)) (finiteProb_or_le _ _)
  by_cases hold : average (f c) < d
  · exact Or.inl hold
  · exact Or.inr (by linarith only [hc, le_of_not_gt hold])

theorem finiteProb_sample_eval [Nonempty V] {t : ℕ} (j : Fin t) (B : V → Prop)
    [DecidablePred B] :
    finiteProb (fun σ : Fin t → V => B (σ j)) = finiteProb B := by
  rw [finiteProb_eq_average_indicator, average_eq_mean, ← pi_uniformWeight]
  rw [mean_coordinate_lift (μ := fun _ : Fin t => uniformWeight V)
    (fun _ => isProbabilityWeight_uniformWeight) j (fun v => if B v then (1 : ℝ) else 0)]
  rw [← average_eq_mean, ← finiteProb_eq_average_indicator]

/-- Avoiding a small set at every occurrence costs at most the sample
length times its original relative size. -/
theorem finiteProb_sample_hits_le [Nonempty V] {t : ℕ} (B : V → Prop)
    [DecidablePred B] :
    finiteProb (fun σ : Fin t → V => ∃ j, B (σ j)) ≤ (t : ℝ) * finiteProb B := by
  have h := finiteProb_exists_le (fun (j : Fin t) (σ : Fin t → V) => B (σ j))
  simp only [finiteProb_sample_eval, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  convert h using 1
  congr 1

end SingletonTransfer.Reduced.Sampling
