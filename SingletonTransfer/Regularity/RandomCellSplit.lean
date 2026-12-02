module

public import SingletonTransfer.Reduced.SamplingBasic

/-!
# Simultaneous random colour splitting of a finite set

Independent uniform colours have the exact expected test counts. Changing
one colour changes any count by at most one. Finite bounded differences and
a union bound over both signs, all colours and all tests give one actual
colour map satisfying every prescribed discrepancy bound simultaneously.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.RandomSplit

open scoped BigOperators
open WeightedKernel Reduced.Sampling

universe u v w

attribute [local instance] Classical.propDecidable

/-- The two-sided finite concentration interface, obtained by applying the
proved lower-tail theorem to both signs of every actual function. -/
theorem exists_forall_abs_sub_mean_lt
    {I : Type u} {C : Type v} {A : Type w}
    [Fintype I] [DecidableEq I] [Fintype C] [Fintype A]
    (w : C → ℝ) (hw : Palette.IsProbabilityWeight w)
    (f : A → (I → C) → ℝ) (c : I → ℝ)
    (hchange : ∀ a i x b, |f a x - f a (Function.update x i b)| ≤ c i)
    (ε t : ℝ) (hε : 0 ≤ ε) (ht : t * ∑ i, c i ^ 2 ≤ 1)
    (hp : 2 * (Fintype.card A : ℝ) * Real.exp (-2 * ε ^ 2 * t) < 1) :
    ∃ x, ∀ a, |f a x - (∑ y, f a y * ∏ i, w (y i))| < ε := by
  let g (a : A × Bool) (x : I → C) : ℝ := if a.2 then f a.1 x else -f a.1 x
  have hg (a : A × Bool) (i : I) (x : I → C) (b : C) :
      |g a x - g a (Function.update x i b)| ≤ c i := by
    cases a with
    | mk a s =>
      cases s
      · simpa only [g, Bool.false_eq_true, ite_false, neg_sub_neg, abs_sub_comm] using
          hchange a i x b
      · exact hchange a i x b
  have hp' : (Fintype.card (A × Bool) : ℝ) * Real.exp (-2 * ε ^ 2 * t) < 1 := by
    simpa only [Fintype.card_prod, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat,
      mul_comm (Fintype.card A : ℝ) 2] using hp
  obtain ⟨x, hx⟩ := Probability.exists_forall_above_mean_sub_of_bounded_differences
    w hw g c hg ε t hε ht hp'
  refine ⟨x, fun a => ?_⟩
  have hlo := hx (a, true)
  have hhi := hx (a, false)
  simp only [g, ite_true] at hlo
  simp only [g, Bool.false_eq_true, ite_false, neg_mul, Finset.sum_neg_distrib] at hhi
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

variable {I : Type u} {q : ℕ}

/-- The actual number of points of a test assigned one chosen colour. -/
def colourCount (χ : I → Fin q) (S : Finset I) (c : Fin q) : ℝ :=
  (S.filter (fun x => χ x = c)).card

theorem colourCount_eq_sum (χ : I → Fin q) (S : Finset I) (c : Fin q) :
    colourCount χ S c = ∑ x ∈ S, if χ x = c then (1 : ℝ) else 0 := by
  simp only [colourCount, Finset.card_filter, Nat.cast_sum, Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero]

/-- Recolouring one point has influence at most one, for every actual test. -/
theorem colourCount_update_bound [DecidableEq I]
    (χ : I → Fin q) (S : Finset I) (c : Fin q) (i : I) (b : Fin q) :
    |colourCount χ S c - colourCount (Function.update χ i b) S c| ≤ 1 := by
  rw [colourCount_eq_sum, colourCount_eq_sum, ← Finset.sum_sub_distrib]
  by_cases hi : i ∈ S
  · rw [Finset.sum_eq_single i]
    · simp only [Function.update_self]
      split_ifs <;> norm_num
    · intro j _ hji
      simp only [Function.update_of_ne hji, sub_self]
    · exact fun h => (h hi).elim
  · have hzero : (∑ x ∈ S,
        ((if χ x = c then (1 : ℝ) else 0) -
          (if Function.update χ i b x = c then 1 else 0))) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have hji : j ≠ i := fun h => hi (h ▸ hj)
      simp only [Function.update_of_ne hji, sub_self]
    rw [hzero, abs_zero]
    norm_num

/-- Under independent uniform colours, every test has its exact expected
one-colour count, including an empty test. -/
theorem mean_colourCount [Fintype I] [DecidableEq I] (hq : 0 < q)
    (S : Finset I) (c : Fin q) :
    (∑ χ : I → Fin q, colourCount χ S c * ∏ i, uniformWeight (Fin q) (χ i)) =
      (S.card : ℝ) / q := by
  let : NeZero q := ⟨Nat.ne_of_gt hq⟩
  have he : mean (piWeight (fun _ : I => uniformWeight (Fin q)))
      (fun χ => colourCount χ S c) = (S.card : ℝ) / q := by
    simp only [colourCount_eq_sum]
    simp_rw [← Finset.sum_coe_sort S]
    change mean (piWeight (fun _ : I => uniformWeight (Fin q)))
      (fun χ : I → Fin q => ∑ x : S, if χ x.val = c then (1 : ℝ) else 0) = _
    rw [mean_sum]
    have hm (x : S) : mean (piWeight (fun _ : I => uniformWeight (Fin q)))
        (fun χ => if χ x.val = c then (1 : ℝ) else 0) = 1 / q := by
      rw [mean_coordinate_lift (X := fun _ : I => Fin q)
        (fun _ => isProbabilityWeight_uniformWeight) x.val
        (fun a => if a = c then (1 : ℝ) else 0)]
      simp [mean, uniformWeight]
    simp only [hm, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    ring
  simpa only [mean, piWeight, mul_comm] using he

/-- A finite family of actual tests admits one simultaneous colour split.
The strict tail budget pays for both signs and every colour/test pair. -/
theorem exists_colour_test_counts {A : Type v} [Fintype A] [Fintype I] [Nonempty I]
    (hq : 0 < q) (S : A → Finset I) {η : ℝ} (hη : 0 ≤ η)
    (hfailure : 2 * (q : ℝ) * Fintype.card A *
      Real.exp (-2 * η ^ 2 / Fintype.card I) < 1) :
    ∃ χ : I → Fin q, ∀ c a, |colourCount χ (S a) c - (S a).card / (q : ℝ)| < η := by
  classical
  let : NeZero q := ⟨Nat.ne_of_gt hq⟩
  have hn : (Fintype.card I : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hbudget : (Fintype.card I : ℝ)⁻¹ * (∑ _i : I, (1 : ℝ) ^ 2) ≤ 1 := by
    simp only [one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [inv_mul_cancel₀ hn]
  have hfail : 2 * (Fintype.card (Fin q × A) : ℝ) *
      Real.exp (-2 * η ^ 2 * (Fintype.card I : ℝ)⁻¹) < 1 := by
    simpa only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul,
      div_eq_mul_inv, mul_assoc] using hfailure
  obtain ⟨χ, hχ⟩ := exists_forall_abs_sub_mean_lt
    (uniformWeight (Fin q)) isProbabilityWeight_uniformWeight
    (fun ca : Fin q × A => fun χ => colourCount χ (S ca.2) ca.1) (fun _ : I => 1)
    (fun ca i χ b => colourCount_update_bound χ (S ca.2) ca.1 i b)
    η (Fintype.card I : ℝ)⁻¹ hη hbudget hfail
  refine ⟨χ, fun c a => ?_⟩
  simpa only [mean_colourCount hq] using hχ (c, a)

/-- Empty source sets have the unique empty colour map and exact zero counts. -/
theorem exists_colour_test_counts_empty {A : Type v} [IsEmpty I]
    (S : A → Finset I) :
    ∃ χ : I → Fin q, ∀ c a, colourCount χ (S a) c = (S a).card / (q : ℝ) := by
  refine ⟨isEmptyElim, fun c a => ?_⟩
  simp [colourCount, Finset.eq_empty_of_isEmpty]

end SingletonTransfer.Regularity.RandomSplit
