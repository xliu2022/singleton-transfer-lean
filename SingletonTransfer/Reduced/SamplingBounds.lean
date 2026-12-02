module

public import SingletonTransfer.Reduced.SamplingBasic

/-!
# Sampling lengths and the final density loss

The sample length depends only on the allowed error, uniformity, and number
of rounds. The final estimate discards collisions among rounds and uses
nonnegativity for their contribution.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Reduced.Sampling

open scoped BigOperators

attribute [local instance] Classical.propDecidable

universe u v

/-- A sample length with enough tail decay for every profile in at most
`r^(k-1)` profiles. -/
theorem exists_sample_length {k r : ℕ} (hk : 0 < k) (hr : 0 < r)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ t : ℕ, 0 < t ∧
      (r : ℝ) ^ (k - 1) * Real.exp (-2 * δ ^ 2 * t) ≤ 1 / (3 * (k : ℝ)) := by
  let B : ℝ := 3 * k * (r : ℝ) ^ (k - 1)
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hrR : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hB : 0 < B := by dsimp [B]; positivity
  have hδ2 : 0 < 2 * δ ^ 2 := by positivity
  obtain ⟨t, ht⟩ := exists_nat_gt (max 0 (Real.log B / (2 * δ ^ 2)))
  have htR : (0 : ℝ) < t := lt_of_le_of_lt (le_max_left _ _) ht
  refine ⟨t, Nat.cast_pos.mp htR, ?_⟩
  have hlog : Real.log B ≤ 2 * δ ^ 2 * t := by
    have hdiv : Real.log B / (2 * δ ^ 2) ≤ t :=
      (lt_of_le_of_lt (le_max_right _ _) ht).le
    simpa only [mul_comm] using (div_le_iff₀ hδ2).mp hdiv
  have hexp : Real.exp (-2 * δ ^ 2 * t) ≤ 1 / B := by
    calc
      _ = Real.exp (-(2 * δ ^ 2 * t)) := by congr 1; ring
      _ ≤ Real.exp (-Real.log B) := Real.exp_le_exp.mpr (neg_le_neg hlog)
      _ = 1 / B := by rw [Real.exp_neg, Real.exp_log hB, one_div]
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < 3 * k)).mpr
  have h := (le_div_iff₀ hB).mp hexp
  dsimp [B] at h
  nlinarith

/-- The contraction step uses error `ε/(2k)` at each changed part. -/
theorem exists_contraction_sample_length {k r : ℕ} (hk : 0 < k) (hr : 0 < r)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℕ, 0 < t ∧ (r : ℝ) ^ (k - 1) *
      Real.exp (-2 * (ε / (2 * (k : ℝ))) ^ 2 * t) ≤ 1 / (3 * (k : ℝ)) :=
  exists_sample_length hk hr
    (div_pos hε (by exact mul_pos (by norm_num) (Nat.cast_pos.mpr hk)))

/-- The profile count and the chosen exponential budget give the bad fraction
required for simultaneous avoidance. -/
theorem bad_sample_fraction_le_budget {V : Type u} [Fintype V] [Nonempty V]
    {A : Type v} [Fintype A] (f : A → V → ℝ)
    (hf : ∀ a v, f a v ∈ Set.Icc (0 : ℝ) 1) {t k r : ℕ}
    (ht : 0 < t) {δ : ℝ} (hδ : 0 ≤ δ)
    (hcard : Fintype.card A ≤ r ^ (k - 1))
    (hbudget : (r : ℝ) ^ (k - 1) * Real.exp (-2 * δ ^ 2 * t) ≤
      1 / (3 * (k : ℝ))) :
    SamplingProbability.finiteProb (fun x : Fin t → V =>
      ∃ a, average (f a ∘ x) ≤ average (f a) - δ) ≤ 1 / (3 * (k : ℝ)) := by
  refine (bad_sample_fraction_le f hf ht hδ).trans (le_trans ?_ hbudget)
  apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
  exact_mod_cast hcard

/-- The same bad-sample bound in cardinality form, for an avoidance lemma. -/
theorem bad_sample_card_le_budget {V : Type u} [Fintype V] [Nonempty V]
    {A : Type v} [Fintype A] (f : A → V → ℝ)
    (hf : ∀ a v, f a v ∈ Set.Icc (0 : ℝ) 1) {t k r : ℕ}
    (ht : 0 < t) {δ : ℝ} (hδ : 0 ≤ δ)
    (hcard : Fintype.card A ≤ r ^ (k - 1))
    (hbudget : (r : ℝ) ^ (k - 1) * Real.exp (-2 * δ ^ 2 * t) ≤
      1 / (3 * (k : ℝ))) :
    ((Finset.univ.filter (fun x : Fin t → V =>
      ∃ a, average (f a ∘ x) ≤ average (f a) - δ)).card : ℝ) ≤
      1 / (3 * (k : ℝ)) * (Fintype.card V : ℝ) ^ t := by
  have h := bad_sample_fraction_le_budget f hf ht hδ hcard hbudget
  have hn : (0 : ℝ) < Fintype.card (Fin t → V) := Nat.cast_pos.mpr Fintype.card_pos
  have h' := (div_le_iff₀ hn).mp h
  simpa only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] using h'

/-- There are enough rounds to make their collision probability at most half
the prescribed error. -/
theorem exists_round_count (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℕ, 0 < r ∧ (k.choose 2 : ℝ) / r ≤ ε / 2 := by
  obtain ⟨r, hr⟩ := exists_nat_gt (2 * (k.choose 2 : ℝ) / ε)
  have hrR : (0 : ℝ) < r :=
    lt_of_le_of_lt (div_nonneg (by positivity) hε.le) hr
  refine ⟨r, Nat.cast_pos.mp hrR, (div_le_iff₀ hrR).mpr ?_⟩
  have h := (div_lt_iff₀ hε).mp hr
  linarith

/-- The fraction of round tuples having a collision satisfies the sharp
birthday union bound. -/
theorem average_round_collision_le {k r : ℕ} (hr : 0 < r) :
    average (fun x : Fin k → Fin r => if Function.Injective x then (0 : ℝ) else 1) ≤
      (k.choose 2 : ℝ) / r := by
  let : NeZero r := ⟨Nat.ne_of_gt hr⟩
  have hi : average (fun x : Fin k → Fin r =>
      if Function.Injective x then (1 : ℝ) else 0) =
      (r.descFactorial k : ℝ) / (r : ℝ) ^ k := by
    unfold average
    rw [WeightedKernel.sum_injective_position_constant]
    simp only [mul_one, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  have hsum : average (fun x : Fin k → Fin r =>
      if Function.Injective x then (1 : ℝ) else 0) +
      average (fun x : Fin k → Fin r =>
        if Function.Injective x then (0 : ℝ) else 1) = 1 := by
    rw [← average_add]
    have he : (fun x : Fin k → Fin r =>
        (if Function.Injective x then (1 : ℝ) else 0) +
          (if Function.Injective x then (0 : ℝ) else 1)) = fun _ => 1 := by
      funext x
      split <;> simp
    rw [he, average_const]
  rw [hi] at hsum
  have hb := WeightedKernel.one_sub_choose_div_le_descFactorial_div_pow hr k
  linarith

/-- Averaging over all rounds loses at most the birthday collision fraction.
No lower bound on `d` is needed. -/
theorem average_round_density_ge {k r : ℕ} (hr : 0 < r)
    (g : (Fin k → Fin r) → ℝ) {d ε : ℝ} (hd : d ≤ 1) (hε : 0 ≤ ε)
    (hcollision : (k.choose 2 : ℝ) / r ≤ ε / 2)
    (hg : ∀ x, 0 ≤ g x)
    (hinj : ∀ x, Function.Injective x → d - ε / 2 ≤ g x) :
    d - ε ≤ average g := by
  let : NeZero r := ⟨Nat.ne_of_gt hr⟩
  have hp (x : Fin k → Fin r) :
      d - ε / 2 ≤ g x + (if Function.Injective x then (0 : ℝ) else 1) := by
    by_cases hx : Function.Injective x
    · simpa only [hx, ite_true, add_zero] using hinj x hx
    · simp only [hx, ite_false]
      linarith [hg x]
  have ha := average_mono hp
  rw [average_const, average_add] at ha
  have hc := (average_round_collision_le (k := k) hr).trans hcollision
  linarith

end SingletonTransfer.Reduced.Sampling
