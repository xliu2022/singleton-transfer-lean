module

public import SingletonTransfer.Regularity.RandomCellSplitSets

/-!
# Random splitting with prescribed colour probabilities

The concentration bound is independent of the colour probabilities. In
particular, a probability may be zero and may be chosen from the actual
source sizes after the uniform class-order threshold has been fixed.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.RandomSplit

open scoped BigOperators
open WeightedKernel Reduced.Sampling

universe u v

attribute [local instance] Classical.propDecidable

variable {I : Type u} {q : ℕ}

/-- Independent colours of arbitrary probabilities give the exact weighted
test count, including zero-probability colours and empty tests. -/
theorem mean_colourCount_weighted [Fintype I] [DecidableEq I]
    (w : Fin q → ℝ) (hw : Palette.IsProbabilityWeight w)
    (S : Finset I) (c : Fin q) :
    (∑ χ : I → Fin q, colourCount χ S c * ∏ i, w (χ i)) = w c * S.card := by
  have he : mean (piWeight (fun _ : I => w))
      (fun χ => colourCount χ S c) = w c * S.card := by
    simp only [colourCount_eq_sum]
    simp_rw [← Finset.sum_coe_sort S]
    change mean (piWeight (fun _ : I => w))
      (fun χ : I → Fin q => ∑ x : S, if χ x.val = c then (1 : ℝ) else 0) = _
    rw [mean_sum]
    have hm (x : S) : mean (piWeight (fun _ : I => w))
        (fun χ => if χ x.val = c then (1 : ℝ) else 0) = w c := by
      rw [mean_coordinate_lift (X := fun _ : I => Fin q)
        (fun _ => hw) x.val (fun a => if a = c then (1 : ℝ) else 0)]
      simp [mean]
    simp only [hm, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    ring
  simpa only [mean, piWeight, mul_comm] using he

/-- The same finite tail bound works uniformly over every probability vector. -/
theorem exists_weighted_colour_test_counts {A : Type v} [Fintype A]
    [Fintype I] [Nonempty I]
    (w : Fin q → ℝ) (hw : Palette.IsProbabilityWeight w)
    (S : A → Finset I) {η : ℝ} (hη : 0 ≤ η)
    (hfailure : 2 * (q : ℝ) * Fintype.card A *
      Real.exp (-2 * η ^ 2 / Fintype.card I) < 1) :
    ∃ χ : I → Fin q, ∀ c a,
      |colourCount χ (S a) c - w c * (S a).card| < η := by
  classical
  have hn : (Fintype.card I : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hbudget : (Fintype.card I : ℝ)⁻¹ * (∑ _i : I, (1 : ℝ) ^ 2) ≤ 1 := by
    simp only [one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [inv_mul_cancel₀ hn]
  have hfail : 2 * (Fintype.card (Fin q × A) : ℝ) *
      Real.exp (-2 * η ^ 2 * (Fintype.card I : ℝ)⁻¹) < 1 := by
    simpa only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul,
      div_eq_mul_inv, mul_assoc] using hfailure
  obtain ⟨χ, hχ⟩ := exists_forall_abs_sub_mean_lt w hw
    (fun ca : Fin q × A => fun χ => colourCount χ (S ca.2) ca.1)
    (fun _ : I => 1)
    (fun ca i χ b => colourCount_update_bound χ (S ca.2) ca.1 i b)
    η (Fintype.card I : ℝ)⁻¹ hη hbudget hfail
  exact ⟨χ, fun c a => by simpa only [mean_colourCount_weighted w hw] using hχ (c, a)⟩

variable {X : Type u} [DecidableEq X]

/-- Actual finite source cells inherit the weighted test-count estimate. -/
theorem exists_weighted_split_test_counts {A : Type v} [Fintype A]
    (E : Finset X) (hE : E.Nonempty)
    (w : Fin q → ℝ) (hw : Palette.IsProbabilityWeight w)
    (S : A → Finset X) {η : ℝ} (hη : 0 ≤ η)
    (hfailure : 2 * (q : ℝ) * Fintype.card A *
      Real.exp (-2 * η ^ 2 / E.card) < 1) :
    ∃ χ : E → Fin q, ∀ c a,
      |((cell E χ c ∩ S a).card : ℝ) - w c * (E ∩ S a).card| < η := by
  let : Nonempty E := hE.to_subtype
  obtain ⟨χ, hχ⟩ := exists_weighted_colour_test_counts w hw (restrictedTest E ∘ S) hη
    (by simpa only [Fintype.card_coe] using hfailure)
  refine ⟨χ, fun c a => ?_⟩
  simpa only [Function.comp_apply, colourCount_restrictedTest, card_restrictedTest]
    using hχ c a

/-- Adding the full source as one test controls weighted cell sizes as well. -/
theorem exists_weighted_split_test_counts_and_sizes {A : Type v} [Fintype A]
    (E : Finset X) (hE : E.Nonempty)
    (w : Fin q → ℝ) (hw : Palette.IsProbabilityWeight w)
    (S : A → Finset X) {η : ℝ} (hη : 0 ≤ η)
    (hfailure : 2 * (q : ℝ) * (Fintype.card A + 1) *
      Real.exp (-2 * η ^ 2 / E.card) < 1) :
    ∃ χ : E → Fin q,
      (∀ c, |((cell E χ c).card : ℝ) - w c * E.card| < η) ∧
      (∀ c a, |((cell E χ c ∩ S a).card : ℝ) - w c * (E ∩ S a).card| < η) := by
  let tests : Option A → Finset X := fun a => a.elim E S
  obtain ⟨χ, hχ⟩ := exists_weighted_split_test_counts E hE w hw tests hη
    (by simpa only [Fintype.card_option, Nat.cast_add, Nat.cast_one] using hfailure)
  refine ⟨χ, ?_, fun c a => hχ c (some a)⟩
  intro c
  simpa only [tests, Option.elim_none, Finset.inter_eq_left.mpr (cell_subset E χ c),
    Finset.inter_self] using hχ c none

end SingletonTransfer.Regularity.RandomSplit
