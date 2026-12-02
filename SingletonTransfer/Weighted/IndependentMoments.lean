module

public import SingletonTransfer.Weighted.PiKernel
public import SingletonTransfer.Weighted.IndependentSets

/-!
# Fourth moments of independent coordinate functions

The expectations below use the actual finite product probability weights.
Splitting off one coordinate gives the fourth-power expansion; the terms
with a first power vanish because every coordinate function is centered.
The final indicator estimate is a polynomial form of Hölder, proved using
two applications of weighted Cauchy--Schwarz.
-/

@[expose] public section

namespace SingletonTransfer.WeightedKernel

open scoped BigOperators

universe u v w

section Binary

variable {A : Type u} {B : Type v} [Fintype A] [Fintype B]

private theorem mean_add_eq (μ f g : A → ℝ) :
    mean μ (fun x => f x + g x) = mean μ f + mean μ g := by
  simp only [mean, mul_add, Finset.sum_add_distrib]

private theorem mean_mul_left_eq (μ f : A → ℝ) (c : ℝ) :
    mean μ (fun x => c * f x) = c * mean μ f := by
  simp only [mean, Finset.mul_sum, mul_left_comm]

private theorem mean_mul_right_eq (μ f : A → ℝ) (c : ℝ) :
    mean μ (fun x => f x * c) = mean μ f * c := by
  simp only [mean, Finset.sum_mul, mul_assoc]

private theorem mean_const_eq {μ : A → ℝ}
    (hμ : Palette.IsProbabilityWeight μ) (c : ℝ) :
    mean μ (fun _ => c) = c := by
  simp only [mean, ← Finset.sum_mul, hμ.2, one_mul]

/-- The expectation of a product of two coordinate functions factors. -/
theorem mean_prod_mul (μ : A → ℝ) (ν : B → ℝ) (f : A → ℝ) (g : B → ℝ) :
    mean (prodWeight μ ν) (fun p => f p.1 * g p.2) = mean μ f * mean ν g := by
  rw [mean_prod]
  simp_rw [mean_mul_left_eq]
  exact mean_mul_right_eq μ f _

private theorem mean_prod_fst_eq (μ : A → ℝ) {ν : B → ℝ}
    (hν : Palette.IsProbabilityWeight ν) (f : A → ℝ) :
    mean (prodWeight μ ν) (fun p => f p.1) = mean μ f := by
  rw [mean_prod]
  simp_rw [mean_const_eq hν]

private theorem mean_prod_snd_eq {μ : A → ℝ} (ν : B → ℝ)
    (hμ : Palette.IsProbabilityWeight μ) (g : B → ℝ) :
    mean (prodWeight μ ν) (fun p => g p.2) = mean ν g := by
  rw [mean_prod]
  change mean μ (fun _ => mean ν g) = mean ν g
  exact mean_const_eq hμ (mean ν g)

theorem mean_prod_add {μ : A → ℝ} {ν : B → ℝ}
    (hμ : Palette.IsProbabilityWeight μ) (hν : Palette.IsProbabilityWeight ν)
    (f : A → ℝ) (g : B → ℝ) :
    mean (prodWeight μ ν) (fun p => f p.1 + g p.2) = mean μ f + mean ν g := by
  rw [mean_prod]
  simp_rw [mean_add_eq, mean_const_eq hν]
  rw [mean_const_eq hμ]

/-- Centered independent functions have additive second moments. -/
theorem normSq_prod_add {μ : A → ℝ} {ν : B → ℝ}
    (hμ : Palette.IsProbabilityWeight μ) (hν : Palette.IsProbabilityWeight ν)
    (f : A → ℝ) (g : B → ℝ) (hf : mean μ f = 0) (hg : mean ν g = 0) :
    normSq (prodWeight μ ν) (fun p => f p.1 + g p.2) = normSq μ f + normSq ν g := by
  change mean (prodWeight μ ν) (fun p => (f p.1 + g p.2) ^ 2) = _
  have he : (fun p : A × B => (f p.1 + g p.2) ^ 2) =
      fun p => (f p.1) ^ 2 + 2 * (f p.1 * g p.2) + (g p.2) ^ 2 := by
    funext p
    ring
  rw [he]
  simp only [mean_add_eq, mean_mul_left_eq]
  rw [mean_prod_fst_eq μ hν (fun x => (f x) ^ 2), mean_prod_mul μ ν f g,
    mean_prod_snd_eq ν hμ (fun y => (g y) ^ 2), hf, hg]
  simp only [mul_zero, add_zero]
  rfl

/-- The exact fourth-moment expansion for two independent centered functions. -/
theorem fourthMoment_prod_add {μ : A → ℝ} {ν : B → ℝ}
    (hμ : Palette.IsProbabilityWeight μ) (hν : Palette.IsProbabilityWeight ν)
    (f : A → ℝ) (g : B → ℝ) (hf : mean μ f = 0) (hg : mean ν g = 0) :
    mean (prodWeight μ ν) (fun p => (f p.1 + g p.2) ^ 4) =
      mean μ (fun x => (f x) ^ 4) + 6 * normSq μ f * normSq ν g +
        mean ν (fun y => (g y) ^ 4) := by
  have he : (fun p : A × B => (f p.1 + g p.2) ^ 4) =
      fun p => (f p.1) ^ 4 + 4 * ((f p.1) ^ 3 * g p.2) +
        6 * ((f p.1) ^ 2 * (g p.2) ^ 2) + 4 * (f p.1 * (g p.2) ^ 3) +
        (g p.2) ^ 4 := by
    funext p
    ring
  rw [he]
  simp only [mean_add_eq, mean_mul_left_eq]
  rw [mean_prod_fst_eq μ hν (fun x => (f x) ^ 4),
    mean_prod_mul μ ν (fun x => (f x) ^ 3) g,
    mean_prod_mul μ ν (fun x => (f x) ^ 2) (fun y => (g y) ^ 2),
    mean_prod_mul μ ν f (fun y => (g y) ^ 3),
    mean_prod_snd_eq ν hμ (fun y => (g y) ^ 4), hf, hg]
  simp only [mul_zero, zero_mul, add_zero]
  simp only [mean, normSq]
  ring

/-- A bounded coordinate has fourth moment at most its variance times `M²`. -/
theorem fourthMoment_le_of_abs_le {μ : A → ℝ} (hμ : ∀ x, 0 ≤ μ x)
    (f : A → ℝ) {M : ℝ} (hf : ∀ x, |f x| ≤ M) :
    mean μ (fun x => (f x) ^ 4) ≤ M ^ 2 * normSq μ f := by
  unfold mean normSq
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  have hM : 0 ≤ M := (abs_nonneg (f x)).trans (hf x)
  have hs : (f x) ^ 2 ≤ M ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg (f x)) hM).mpr (hf x)
  have hm := mul_le_mul_of_nonneg_right hs (sq_nonneg (f x))
  have hw := mul_le_mul_of_nonneg_left hm (hμ x)
  nlinarith only [hw]

end Binary

section Coordinates

variable {ι : Type u} [Fintype ι] [DecidableEq ι]
variable {X : ι → Type v} [∀ i, Fintype (X i)]

def coordinateSum (g : ∀ i, X i → ℝ) (x : ∀ i, X i) : ℝ := ∑ i, g i (x i)

omit [∀ i, Fintype (X i)] in
theorem coordinateSum_split (g : ∀ i, X i → ℝ) (i : ι) (x : ∀ i, X i) :
    coordinateSum g x = g i (x i) +
      coordinateSum (fun j : { j // j ≠ i } => g j) (fun j => x j) :=
  Fintype.sum_eq_add_sum_subtype_ne _ i

private theorem mean_coordinateSum_split (μ : ∀ i, X i → ℝ)
    (g : ∀ i, X i → ℝ) (i : ι) (φ : ℝ → ℝ) :
    mean (piWeight μ) (fun x => φ (coordinateSum g x)) =
      mean (prodWeight (μ i) (piWeight (fun j : { j // j ≠ i } => μ j)))
        (fun p => φ (g i p.1 + coordinateSum (fun j : { j // j ≠ i } => g j) p.2)) := by
  let e := Equiv.piSplitAt i X
  have hw : piWeight μ = fun x =>
      prodWeight (μ i) (piWeight (fun j : { j // j ≠ i } => μ j)) (e x) :=
    funext (piWeight_split μ i)
  have hs (x : ∀ i, X i) : coordinateSum g x = g i (e x).1 +
      coordinateSum (fun j : { j // j ≠ i } => g j) (e x).2 :=
    coordinateSum_split g i x
  rw [hw, mean_equiv e]
  simp only [hs, Equiv.apply_symm_apply]

/-- Independent centered coordinate functions have zero mean and additive variance. -/
theorem coordinateSum_moments {μ : ∀ i, X i → ℝ} {g : ∀ i, X i → ℝ}
    (hμ : ∀ i, Palette.IsProbabilityWeight (μ i)) (hg : ∀ i, mean (μ i) (g i) = 0) :
    mean (piWeight μ) (coordinateSum g) = 0 ∧
      normSq (piWeight μ) (coordinateSum g) = ∑ i, normSq (μ i) (g i) := by
  classical
  generalize hn : Fintype.card ι = n
  induction n using Nat.strong_induction_on generalizing ι with
  | h n ih =>
    cases isEmpty_or_nonempty ι with
    | inl hempty =>
      let : IsEmpty ι := hempty
      simp [coordinateSum, mean, normSq]
    | inr hnonempty =>
      obtain ⟨i⟩ := hnonempty
      have hcard : Fintype.card { j : ι // j ≠ i } < n := by
        rw [← hn]
        exact Fintype.card_subtype_lt (x := i) (not_not.mpr rfl)
      have hrest := ih (Fintype.card { j : ι // j ≠ i }) hcard
        (ι := { j : ι // j ≠ i }) (X := fun j => X j)
        (μ := fun j => μ j) (g := fun j => g j) (fun j => hμ j) (fun j => hg j) rfl
      have hμrest := isProbabilityWeight_pi (fun j : { j // j ≠ i } => hμ j)
      constructor
      · change mean (piWeight μ) (fun x => id (coordinateSum g x)) = 0
        rw [mean_coordinateSum_split μ g i id]
        change mean _ (fun p : X i × (∀ j : { j // j ≠ i }, X j) =>
          g i p.1 + coordinateSum _ p.2) = 0
        rw [mean_prod_add (hμ i) hμrest, hg i, hrest.1, zero_add]
      · change mean (piWeight μ) (fun x => (coordinateSum g x) ^ 2) = _
        rw [mean_coordinateSum_split μ g i (fun z => z ^ 2)]
        change normSq _ (fun p : X i × (∀ j : { j // j ≠ i }, X j) =>
          g i p.1 + coordinateSum _ p.2) = _
        rw [normSq_prod_add (hμ i) hμrest _ _ (hg i) hrest.1, hrest.2]
        exact (Fintype.sum_eq_add_sum_subtype_ne (fun j => normSq (μ j) (g j)) i).symm

theorem mean_coordinateSum_eq_zero {μ : ∀ i, X i → ℝ} {g : ∀ i, X i → ℝ}
    (hμ : ∀ i, Palette.IsProbabilityWeight (μ i)) (hg : ∀ i, mean (μ i) (g i) = 0) :
    mean (piWeight μ) (coordinateSum g) = 0 :=
  (coordinateSum_moments hμ hg).1

theorem normSq_coordinateSum_eq {μ : ∀ i, X i → ℝ} {g : ∀ i, X i → ℝ}
    (hμ : ∀ i, Palette.IsProbabilityWeight (μ i)) (hg : ∀ i, mean (μ i) (g i) = 0) :
    normSq (piWeight μ) (coordinateSum g) = ∑ i, normSq (μ i) (g i) :=
  (coordinateSum_moments hμ hg).2

/-- The fourth moment of a sum of centered independent coordinates is bounded
by `M² W + 3 W²`, where `W` is its actual second moment. -/
theorem fourthMoment_coordinateSum_le {μ : ∀ i, X i → ℝ} {g : ∀ i, X i → ℝ}
    (hμ : ∀ i, Palette.IsProbabilityWeight (μ i))
    (hg : ∀ i, mean (μ i) (g i) = 0) {M : ℝ} (hgM : ∀ i x, |g i x| ≤ M) :
    mean (piWeight μ) (fun x => (coordinateSum g x) ^ 4) ≤
      M ^ 2 * normSq (piWeight μ) (coordinateSum g) +
        3 * (normSq (piWeight μ) (coordinateSum g)) ^ 2 := by
  classical
  generalize hn : Fintype.card ι = n
  induction n using Nat.strong_induction_on generalizing ι with
  | h n ih =>
    cases isEmpty_or_nonempty ι with
    | inl hempty =>
      let : IsEmpty ι := hempty
      simp [coordinateSum, mean, normSq]
    | inr hnonempty =>
      obtain ⟨i⟩ := hnonempty
      have hcard : Fintype.card { j : ι // j ≠ i } < n := by
        rw [← hn]
        exact Fintype.card_subtype_lt (x := i) (not_not.mpr rfl)
      have hrest := ih (Fintype.card { j : ι // j ≠ i }) hcard
        (ι := { j : ι // j ≠ i }) (X := fun j => X j)
        (μ := fun j => μ j) (g := fun j => g j)
        (fun j => hμ j) (fun j => hg j) (fun j => hgM j) rfl
      have hμrest := isProbabilityWeight_pi (fun j : { j // j ≠ i } => hμ j)
      have hmeanrest := mean_coordinateSum_eq_zero
        (fun j : { j // j ≠ i } => hμ j) (fun j => hg j)
      have hnorm : normSq (piWeight μ) (coordinateSum g) =
          normSq (μ i) (g i) + normSq (piWeight (fun j : { j // j ≠ i } => μ j))
            (coordinateSum (fun j : { j // j ≠ i } => g j)) := by
        change mean (piWeight μ) (fun x => (coordinateSum g x) ^ 2) = _
        rw [mean_coordinateSum_split μ g i (fun z => z ^ 2)]
        exact normSq_prod_add (hμ i) hμrest _ _ (hg i) hmeanrest
      rw [mean_coordinateSum_split μ g i (fun z => z ^ 4),
        fourthMoment_prod_add (hμ i) hμrest _ _ (hg i) hmeanrest, hnorm]
      have hi := fourthMoment_le_of_abs_le (hμ i).1 (g i) (hgM i)
      nlinarith only [hi, hrest, sq_nonneg (normSq (μ i) (g i))]

end Coordinates

section Indicator

variable {A : Type w} [Fintype A]

/-- Polynomial Hölder for an indicator, using two weighted Cauchy--Schwarz
inequalities. No positivity or probability normalization of `g` is needed. -/
theorem indicator_holder_fourth {μ : A → ℝ} (hμ : ∀ x, 0 ≤ μ x)
    (F : Finset A) (g : A → ℝ) :
    (inner μ (indicator F) g) ^ 4 ≤
      (mass μ F) ^ 3 * mean μ (fun x => (g x) ^ 4) := by
  classical
  let a : A → ℝ := fun x => μ x * indicator F x
  have ha (x : A) : 0 ≤ a x := by
    dsimp [a]
    by_cases hx : x ∈ F
    · simpa [indicator, hx] using hμ x
    · simp [indicator, hx]
  have haSum : (∑ x, a x) = mass μ F := mean_indicator μ F
  have hm := mass_nonneg hμ F
  have hv := normSq_nonneg ha g
  have h1 : (inner μ (indicator F) g) ^ 2 ≤ mass μ F * normSq a g := by
    have h := weighted_sum_sq_le ha g
    rw [haSum] at h
    exact h
  have h2 : (normSq a g) ^ 2 ≤ mass μ F * mean a (fun x => (g x) ^ 4) := by
    have h := weighted_sum_sq_le ha (fun x => (g x) ^ 2)
    rw [haSum] at h
    have hp : (fun x : A => ((g x) ^ 2) ^ 2) = fun x => (g x) ^ 4 := by
      funext x
      ring
    change (normSq a g) ^ 2 ≤ mass μ F * mean a (fun x => ((g x) ^ 2) ^ 2) at h
    rwa [hp] at h
  have hfull : mean a (fun x => (g x) ^ 4) ≤ mean μ (fun x => (g x) ^ 4) := by
    apply Finset.sum_le_sum
    intro x _
    by_cases hx : x ∈ F
    · simp [a, indicator, hx]
    · simp only [a, indicator, ite_eq_right hx, mul_zero, zero_mul]
      exact mul_nonneg (hμ x) (by positivity)
  have h2full := h2.trans (mul_le_mul_of_nonneg_left hfull hm)
  calc
    (inner μ (indicator F) g) ^ 4 = ((inner μ (indicator F) g) ^ 2) ^ 2 := by ring
    _ ≤ (mass μ F * normSq a g) ^ 2 :=
      (sq_le_sq₀ (sq_nonneg _) (mul_nonneg hm hv)).mpr h1
    _ = (mass μ F) ^ 2 * (normSq a g) ^ 2 := by ring
    _ ≤ (mass μ F) ^ 2 * (mass μ F * mean μ (fun x => (g x) ^ 4)) :=
      mul_le_mul_of_nonneg_left h2full (sq_nonneg _)
    _ = (mass μ F) ^ 3 * mean μ (fun x => (g x) ^ 4) := by ring

end Indicator

end SingletonTransfer.WeightedKernel
