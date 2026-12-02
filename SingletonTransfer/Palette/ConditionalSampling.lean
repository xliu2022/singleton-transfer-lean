module

public import SingletonTransfer.Weighted.SamplingRestriction
public import SingletonTransfer.Palette.Stationarity

/-!
# Failure probabilities after fixing one sampled color

For an injective selection of positions, the failure probability is either
one minus a conditional degree or one minus the palette polynomial. Summing
over the possible fixed positions uses each conditional degree exactly once.
-/

@[expose] public section

namespace SingletonTransfer.Palette

open scoped BigOperators
open WeightedKernel

attribute [local instance] Classical.propDecidable

universe v
variable {k n : ℕ} {V : Type v} [Fintype V]

omit [Fintype V] in
theorem fixedSuccess_tuples_eq_conditionalDegree (P : Palette k V) (μ : V → ℝ)
    (s : Fin k) (x : V) :
    fixedSuccess μ P.tuples s x = conditionalDegree P μ s x := by
  classical
  unfold fixedSuccess conditionalDegree
  apply Finset.sum_congr rfl
  intro t _
  unfold fixedWeight
  by_cases ht : t s = x
  · simp only [ite_eq_left ht]
    apply Finset.prod_congr
    · ext j
      simp
    · intro j _
      rfl
  · simp only [ite_eq_right ht]

noncomputable def fixedFailure (P : Palette k V) (μ : V → ℝ)
    (e : Fin k ↪ Fin n) (j : Fin n) (x : V) : ℝ :=
  ∑ t, fixedWeight μ j x t * (if t ∘ e ∈ P.tuples then 0 else 1)

theorem fixedFailure_nonneg (P : Palette k V) {μ : V → ℝ} (hμ : ∀ x, 0 ≤ μ x)
    (e : Fin k ↪ Fin n) (j : Fin n) (x : V) : 0 ≤ fixedFailure P μ e j x := by
  apply Finset.sum_nonneg
  intro t _
  apply mul_nonneg (fixedWeight_nonneg hμ j x t)
  split <;> norm_num

theorem fixedFailure_hit (P : Palette k V) {μ : V → ℝ} (hμ : IsProbabilityWeight μ)
    (e : Fin k ↪ Fin n) (s : Fin k) (x : V) :
    fixedFailure P μ e (e s) x = 1 - conditionalDegree P μ s x := by
  unfold fixedFailure
  rw [sum_fixedWeight_mul_restrict_hit hμ e s x (fun a => if a ∈ P.tuples then 0 else 1),
    sum_fixedWeight_mul_not_mem hμ P.tuples s x, fixedSuccess_tuples_eq_conditionalDegree]

theorem fixedFailure_miss (P : Palette k V) {μ : V → ℝ} (hμ : IsProbabilityWeight μ)
    (e : Fin k ↪ Fin n) (j : Fin n) (hj : j ∉ Set.range e) (x : V) :
    fixedFailure P μ e j x = 1 - weightedValue P μ := by
  unfold fixedFailure
  rw [sum_fixedWeight_mul_restrict_miss hμ e j hj x (fun a => if a ∈ P.tuples then 0 else 1)]
  have h := sum_forbidden_restriction_weight P hμ (id : Fin k → Fin k) Function.injective_id
  simpa [mul_ite, Function.comp_id] using h

/-- Integrating the lower conditional-degree bound gives the same lower
bound for the entire palette polynomial, including zero-weight colors. -/
theorem weightedValue_ge_of_totalDegree (P : Palette k V) (hk : 0 < k)
    {μ : V → ℝ} (hμ : IsProbabilityWeight μ) {δ : ℝ}
    (hdeg : ∀ x, 0 < μ x → (k : ℝ) * (1 - δ) ≤ totalDegree P μ x) :
    1 - δ ≤ weightedValue P μ := by
  have hpoint (x : V) : μ x * ((k : ℝ) * (1 - δ)) ≤ μ x * totalDegree P μ x := by
    by_cases hx : μ x = 0
    · simp [hx]
    · exact mul_le_mul_of_nonneg_left (hdeg x (lt_of_le_of_ne (hμ.1 x) (Ne.symm hx))) (hμ.1 x)
  have hsum := Finset.sum_le_sum (fun x (_ : x ∈ Finset.univ) => hpoint x)
  rw [← Finset.sum_mul, hμ.2, one_mul, sum_weight_mul_totalDegree] at hsum
  exact (mul_le_mul_iff_of_pos_left (Nat.cast_pos.mpr hk : (0 : ℝ) < k)).mp hsum

/-- Fixing each position in turn counts all k conditional degrees once. -/
theorem sum_fixedFailure_positions (P : Palette k V) {μ : V → ℝ}
    (hμ : IsProbabilityWeight μ) (e : Fin k ↪ Fin n) (x : V) :
    (∑ j, fixedFailure P μ e j x) =
      ((n : ℝ) - k) * (1 - weightedValue P μ) + (k : ℝ) - totalDegree P μ x := by
  classical
  let S : Finset (Fin n) := Finset.univ.image e
  have hS (j : Fin n) : j ∈ S ↔ j ∈ Set.range e := by simp [S]
  have hcard : S.card = k := by
    dsimp only [S]
    rw [Finset.card_image_of_injective _ e.injective]
    simp
  have hinside : (∑ j ∈ S, fixedFailure P μ e j x) = (k : ℝ) - totalDegree P μ x := by
    dsimp only [S]
    rw [Finset.sum_image (fun _ _ _ _ h => e.injective h)]
    simp_rw [fixedFailure_hit P hμ]
    simp [Finset.sum_sub_distrib, totalDegree]
  have houtside : (∑ j ∈ Sᶜ, fixedFailure P μ e j x) =
      ((n : ℝ) - k) * (1 - weightedValue P μ) := by
    have he (j : Fin n) (hj : j ∈ Sᶜ) : fixedFailure P μ e j x = 1 - weightedValue P μ := by
      apply fixedFailure_miss P hμ e j
      simpa only [Finset.mem_compl, hS] using hj
    rw [Finset.sum_congr rfl he]
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_compl,
      Fintype.card_fin, hcard]
    rw [Nat.cast_sub (by simpa using Fintype.card_le_of_injective e e.injective)]
  have hsplit := Finset.sum_add_sum_compl S (fun j => fixedFailure P μ e j x)
  rw [hinside, houtside] at hsplit
  linarith

theorem sum_fixedFailure_positions_le (P : Palette k V) (hk : 0 < k)
    {μ : V → ℝ} (hμ : IsProbabilityWeight μ) {δ : ℝ}
    (hdeg : ∀ x, 0 < μ x → (k : ℝ) * (1 - δ) ≤ totalDegree P μ x)
    (e : Fin k ↪ Fin n) (x : V) (hx : 0 < μ x) :
    (∑ j, fixedFailure P μ e j x) ≤ (n : ℝ) * δ := by
  rw [sum_fixedFailure_positions P hμ]
  have hw := weightedValue_ge_of_totalDegree P hk hμ hdeg
  have hn : (0 : ℝ) ≤ (n : ℝ) - k := by
    have he : k ≤ n := by simpa using Fintype.card_le_of_injective e e.injective
    exact sub_nonneg.mpr (Nat.cast_le.mpr he)
  have hmul := mul_le_mul_of_nonneg_left (show 1 - weightedValue P μ ≤ δ by linarith) hn
  have hd := hdeg x hx
  nlinarith

end SingletonTransfer.Palette
