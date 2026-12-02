module

public import SingletonTransfer.Weighted.PiKernel
public import SingletonTransfer.Weighted.IndependentSets

/-!
# Coordinate averages and first-level projections

The coordinate average is an actual finite expectation after fixing one
coordinate. This definition remains valid at colors of weight zero.
-/

@[expose] public section

namespace SingletonTransfer.WeightedKernel

open scoped BigOperators

universe u v w

section Means
variable {A : Type u} {B : Type v} [Fintype A] [Fintype B]

theorem mean_add (μ f g : A → ℝ) :
    mean μ (fun x => f x + g x) = mean μ f + mean μ g := by
  simp only [mean, mul_add, Finset.sum_add_distrib]

theorem mean_sub (μ f g : A → ℝ) :
    mean μ (fun x => f x - g x) = mean μ f - mean μ g := by
  simp only [mean, mul_sub, Finset.sum_sub_distrib]

theorem mean_mul_const (μ f : A → ℝ) (c : ℝ) :
    mean μ (fun x => f x * c) = mean μ f * c := by
  simp only [mean, ← mul_assoc, Finset.sum_mul]

theorem mean_const_mul (μ f : A → ℝ) (c : ℝ) :
    mean μ (fun x => c * f x) = c * mean μ f := by
  simp only [mean, mul_left_comm, Finset.mul_sum]

theorem mean_const {μ : A → ℝ} (hμ : Palette.IsProbabilityWeight μ) (c : ℝ) :
    mean μ (fun _ => c) = c := by
  simp only [mean, ← Finset.sum_mul, hμ.2, one_mul]

theorem mean_sum {J : Type w} [Fintype J] (μ : A → ℝ) (f : J → A → ℝ) :
    mean μ (fun x => ∑ j, f j x) = ∑ j, mean μ (f j) := by
  simp only [mean, Finset.mul_sum]
  exact Finset.sum_comm

theorem mean_swap (μ : A → ℝ) (ν : B → ℝ) (f : A → B → ℝ) :
    mean μ (fun a => mean ν (f a)) = mean ν (fun b => mean μ (fun a => f a b)) := by
  simp only [mean, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  ring

theorem inner_self (μ f : A → ℝ) : inner μ f f = normSq μ f := by
  simp only [inner, normSq, pow_two, mul_assoc]

theorem inner_comm (μ f g : A → ℝ) : inner μ f g = inner μ g f := by
  apply Finset.sum_congr rfl
  intro a _
  ring

theorem inner_add_left (μ f g h : A → ℝ) :
    inner μ (fun x => f x + g x) h = inner μ f h + inner μ g h := by
  simp only [inner, mul_add, add_mul, Finset.sum_add_distrib]

theorem inner_add_right (μ f g h : A → ℝ) :
    inner μ f (fun x => g x + h x) = inner μ f g + inner μ f h := by
  simp only [inner, mul_add, Finset.sum_add_distrib]

theorem inner_sum_right {J : Type w} [Fintype J]
    (μ f : A → ℝ) (g : J → A → ℝ) :
    inner μ f (fun x => ∑ j, g j x) = ∑ j, inner μ f (g j) := by
  simp only [inner, Finset.mul_sum]
  exact Finset.sum_comm

theorem inner_const_left (μ g : A → ℝ) (c : ℝ) :
    inner μ (fun _ => c) g = c * mean μ g := by
  simp only [inner, mean, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ring

theorem normSq_add (μ f g : A → ℝ) :
    normSq μ (fun x => f x + g x) = normSq μ f + 2 * inner μ f g + normSq μ g := by
  have he (x : A) : μ x * (f x + g x) ^ 2 =
      μ x * (f x) ^ 2 + 2 * (μ x * f x * g x) + μ x * (g x) ^ 2 := by ring
  simp only [normSq, he, Finset.sum_add_distrib, ← Finset.mul_sum, inner]

theorem normSq_const {μ : A → ℝ} (hμ : Palette.IsProbabilityWeight μ) (c : ℝ) :
    normSq μ (fun _ => c) = c ^ 2 := by
  simp only [normSq, ← Finset.sum_mul, hμ.2, one_mul]

end Means

variable {ι : Type u} {X : ι → Type v}
variable [Fintype ι] [DecidableEq ι] [∀ i, Fintype (X i)]

def coordinateMean (μ : ∀ i, X i → ℝ) (f : (∀ i, X i) → ℝ) (i : ι) (a : X i) : ℝ :=
  mean (piWeight μ) (fun x => f (Function.update x i a))

def firstLevel (μ : ∀ i, X i → ℝ) (f : (∀ i, X i) → ℝ) (i : ι) (a : X i) : ℝ :=
  coordinateMean μ f i a - mean (piWeight μ) f

def firstLevelSum (μ : ∀ i, X i → ℝ) (f : (∀ i, X i) → ℝ) (x : ∀ i, X i) : ℝ :=
  ∑ i, firstLevel μ f i (x i)

def higherPart (μ : ∀ i, X i → ℝ) (f : (∀ i, X i) → ℝ) (x : ∀ i, X i) : ℝ :=
  f x - mean (piWeight μ) f - firstLevelSum μ f x

theorem mean_pi_split (μ : ∀ i, X i → ℝ) (f : (∀ i, X i) → ℝ) (i : ι) :
    mean (piWeight μ) f = mean (μ i) (fun a =>
      mean (piWeight (fun j : { j // j ≠ i } => μ j))
        (fun z => f ((Equiv.piSplitAt i X).symm (a, z)))) := by
  simpa only [← piWeight_split, mean_prod] using
    (mean_equiv (Equiv.piSplitAt i X)
      (prodWeight (μ i) (piWeight (fun j : { j // j ≠ i } => μ j))) f)

theorem normSq_pi_split (μ : ∀ i, X i → ℝ) (f : (∀ i, X i) → ℝ) (i : ι) :
    normSq (piWeight μ) f =
      normSq (prodWeight (μ i) (piWeight (fun j : { j // j ≠ i } => μ j)))
        (fun p => f ((Equiv.piSplitAt i X).symm p)) := by
  simpa only [← piWeight_split] using
    (normSq_equiv (Equiv.piSplitAt i X)
      (prodWeight (μ i) (piWeight (fun j : { j // j ≠ i } => μ j))) f)

theorem apply_pi_split (μ : ∀ i, X i → ℝ) (K : ∀ i, X i → X i → ℝ)
    (f : (∀ i, X i) → ℝ) (i : ι) (x : ∀ i, X i) :
    apply (piWeight μ) (piKernel K) f x =
      apply (prodWeight (μ i) (piWeight (fun j : { j // j ≠ i } => μ j)))
        (prodKernel (K i) (piKernel (fun j : { j // j ≠ i } => K j)))
        (fun p => f ((Equiv.piSplitAt i X).symm p)) (Equiv.piSplitAt i X x) := by
  simpa only [← piWeight_split, ← piKernel_split] using
    (apply_equiv (Equiv.piSplitAt i X)
      (prodWeight (μ i) (piWeight (fun j : { j // j ≠ i } => μ j)))
      (prodKernel (K i) (piKernel (fun j : { j // j ≠ i } => K j))) f x)

omit [Fintype ι] [∀ i, Fintype (X i)] in
theorem update_piSplitAt_symm (i : ι) (a b : X i)
    (z : ∀ j : { j // j ≠ i }, X j) :
    Function.update ((Equiv.piSplitAt i X).symm (b, z)) i a =
      (Equiv.piSplitAt i X).symm (a, z) := by
  apply (Equiv.piSplitAt i X).injective
  ext j
  · simp [Equiv.piSplitAt]
  · simp [Equiv.piSplitAt, j.property]

theorem coordinateMean_eq_split {μ : ∀ i, X i → ℝ}
    (hμ : ∀ i, Palette.IsProbabilityWeight (μ i))
    (f : (∀ i, X i) → ℝ) (i : ι) (a : X i) :
    coordinateMean μ f i a =
      mean (piWeight (fun j : { j // j ≠ i } => μ j))
        (fun z => f ((Equiv.piSplitAt i X).symm (a, z))) := by
  rw [coordinateMean, mean_pi_split μ _ i]
  simp_rw [update_piSplitAt_symm]
  exact mean_const (hμ i) _

theorem mean_coordinateMean {μ : ∀ i, X i → ℝ}
    (hμ : ∀ i, Palette.IsProbabilityWeight (μ i))
    (f : (∀ i, X i) → ℝ) (i : ι) :
    mean (μ i) (coordinateMean μ f i) = mean (piWeight μ) f := by
  change mean (μ i) (fun a => coordinateMean μ f i a) = _
  simp_rw [coordinateMean_eq_split hμ]
  exact (mean_pi_split μ f i).symm

theorem mean_coordinate_lift {μ : ∀ i, X i → ℝ}
    (hμ : ∀ i, Palette.IsProbabilityWeight (μ i)) (i : ι) (g : X i → ℝ) :
    mean (piWeight μ) (fun x => g (x i)) = mean (μ i) g := by
  rw [mean_pi_split μ _ i]
  simp only [Equiv.piSplitAt_symm_apply, dite_true]
  simp_rw [mean_const (isProbabilityWeight_pi (fun j : { j // j ≠ i } => hμ j))]

theorem coordinateMean_const {μ : ∀ i, X i → ℝ}
    (hμ : ∀ i, Palette.IsProbabilityWeight (μ i)) (c : ℝ) (i : ι) (a : X i) :
    coordinateMean μ (fun _ => c) i a = c := mean_const (isProbabilityWeight_pi hμ) c

theorem coordinateMean_add (μ : ∀ i, X i → ℝ) (f g : (∀ i, X i) → ℝ)
    (i : ι) (a : X i) :
    coordinateMean μ (fun x => f x + g x) i a =
      coordinateMean μ f i a + coordinateMean μ g i a := mean_add _ _ _

theorem coordinateMean_sub (μ : ∀ i, X i → ℝ) (f g : (∀ i, X i) → ℝ)
    (i : ι) (a : X i) :
    coordinateMean μ (fun x => f x - g x) i a =
      coordinateMean μ f i a - coordinateMean μ g i a := mean_sub _ _ _

theorem coordinateMean_sum {J : Type w} [Fintype J] (μ : ∀ i, X i → ℝ)
    (f : J → (∀ i, X i) → ℝ) (i : ι) (a : X i) :
    coordinateMean μ (fun x => ∑ j, f j x) i a = ∑ j, coordinateMean μ (f j) i a :=
  mean_sum _ _

theorem coordinateMean_lift_same {μ : ∀ i, X i → ℝ}
    (hμ : ∀ i, Palette.IsProbabilityWeight (μ i)) (i : ι) (g : X i → ℝ) (a : X i) :
    coordinateMean μ (fun x => g (x i)) i a = g a := by
  simp only [coordinateMean, Function.update_self]
  exact mean_const (isProbabilityWeight_pi hμ) _

theorem coordinateMean_lift_ne {μ : ∀ i, X i → ℝ}
    (hμ : ∀ i, Palette.IsProbabilityWeight (μ i)) {i j : ι} (hji : j ≠ i)
    (g : X j → ℝ) (a : X i) :
    coordinateMean μ (fun x => g (x j)) i a = mean (μ j) g := by
  simp only [coordinateMean, Function.update_of_ne hji]
  exact mean_coordinate_lift hμ j g

theorem mean_firstLevel {μ : ∀ i, X i → ℝ}
    (hμ : ∀ i, Palette.IsProbabilityWeight (μ i)) (f : (∀ i, X i) → ℝ) (i : ι) :
    mean (μ i) (firstLevel μ f i) = 0 := by
  change mean (μ i) (fun a => coordinateMean μ f i a - mean (piWeight μ) f) = 0
  rw [mean_sub_const_eq (hμ i), mean_coordinateMean hμ]
  exact sub_self _

theorem mean_firstLevelSum {μ : ∀ i, X i → ℝ}
    (hμ : ∀ i, Palette.IsProbabilityWeight (μ i)) (f : (∀ i, X i) → ℝ) :
    mean (piWeight μ) (firstLevelSum μ f) = 0 := by
  unfold firstLevelSum
  rw [mean_sum]
  simp_rw [mean_coordinate_lift hμ, mean_firstLevel hμ]
  exact Finset.sum_const_zero

theorem coordinateMean_firstLevelSum {μ : ∀ i, X i → ℝ}
    (hμ : ∀ i, Palette.IsProbabilityWeight (μ i)) (f : (∀ i, X i) → ℝ)
    (i : ι) (a : X i) :
    coordinateMean μ (firstLevelSum μ f) i a = firstLevel μ f i a := by
  unfold firstLevelSum
  rw [coordinateMean_sum]
  rw [Finset.sum_eq_single i]
  · exact coordinateMean_lift_same hμ _ _ _
  · intro j _ hji
    rw [coordinateMean_lift_ne hμ hji, mean_firstLevel hμ]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

theorem mean_higherPart {μ : ∀ i, X i → ℝ}
    (hμ : ∀ i, Palette.IsProbabilityWeight (μ i)) (f : (∀ i, X i) → ℝ) :
    mean (piWeight μ) (higherPart μ f) = 0 := by
  unfold higherPart
  rw [mean_sub, mean_sub_const_eq (isProbabilityWeight_pi hμ), mean_firstLevelSum hμ]
  ring

theorem coordinateMean_higherPart {μ : ∀ i, X i → ℝ}
    (hμ : ∀ i, Palette.IsProbabilityWeight (μ i)) (f : (∀ i, X i) → ℝ)
    (i : ι) (a : X i) :
    coordinateMean μ (higherPart μ f) i a = 0 := by
  unfold higherPart
  rw [coordinateMean_sub, coordinateMean_sub, coordinateMean_const hμ,
    coordinateMean_firstLevelSum hμ]
  simp only [firstLevel]
  ring

/-- Taking a coordinate average is the orthogonal projection onto functions
of that coordinate, expressed without a division by its color weight. -/
theorem inner_coordinateMean {μ : ∀ i, X i → ℝ}
    (hμ : ∀ i, Palette.IsProbabilityWeight (μ i)) (f : (∀ i, X i) → ℝ)
    (i : ι) (g : X i → ℝ) :
    inner (piWeight μ) f (fun x => g (x i)) = inner (μ i) (coordinateMean μ f i) g := by
  have he (a : X i) (z : ∀ j : { j // j ≠ i }, X j) :
      ((Equiv.piSplitAt i X).symm (a, z)) i = a := by simp [Equiv.piSplitAt]
  calc
    inner (piWeight μ) f (fun x => g (x i)) =
        mean (piWeight μ) (fun x => f x * g (x i)) := by
      simp only [inner, mean, mul_assoc]
    _ = mean (μ i) (fun a =>
        mean (piWeight (fun j : { j // j ≠ i } => μ j))
          (fun z => f ((Equiv.piSplitAt i X).symm (a, z)) * g a)) := by
      rw [mean_pi_split μ _ i]
      simp only [he]
    _ = inner (μ i) (coordinateMean μ f i) g := by
      simp_rw [mean_mul_const, ← coordinateMean_eq_split hμ]
      simp only [inner, mean, mul_assoc]

theorem inner_higherPart_coordinate_lift {μ : ∀ i, X i → ℝ}
    (hμ : ∀ i, Palette.IsProbabilityWeight (μ i)) (f : (∀ i, X i) → ℝ)
    (i : ι) (g : X i → ℝ) :
    inner (piWeight μ) (higherPart μ f) (fun x => g (x i)) = 0 := by
  rw [inner_coordinateMean hμ]
  simp only [inner, coordinateMean_higherPart hμ, mul_zero, zero_mul,
    Finset.sum_const_zero]

theorem inner_higherPart_firstLevelSum {μ : ∀ i, X i → ℝ}
    (hμ : ∀ i, Palette.IsProbabilityWeight (μ i)) (f : (∀ i, X i) → ℝ) :
    inner (piWeight μ) (higherPart μ f) (firstLevelSum μ f) = 0 := by
  unfold firstLevelSum
  rw [inner_sum_right]
  simp_rw [inner_higherPart_coordinate_lift hμ]
  exact Finset.sum_const_zero

theorem inner_firstLevelSum_higherPart {μ : ∀ i, X i → ℝ}
    (hμ : ∀ i, Palette.IsProbabilityWeight (μ i)) (f : (∀ i, X i) → ℝ) :
    inner (piWeight μ) (firstLevelSum μ f) (higherPart μ f) = 0 := by
  rw [inner_comm]
  exact inner_higherPart_firstLevelSum hμ f

theorem eq_mean_add_firstLevelSum_add_higherPart (μ : ∀ i, X i → ℝ)
    (f : (∀ i, X i) → ℝ) :
    f = fun x => (mean (piWeight μ) f + firstLevelSum μ f x) + higherPart μ f x := by
  funext x
  dsimp [higherPart]
  ring

theorem normSq_firstLevel_decomposition {μ : ∀ i, X i → ℝ}
    (hμ : ∀ i, Palette.IsProbabilityWeight (μ i)) (f : (∀ i, X i) → ℝ) :
    normSq (piWeight μ) f = (mean (piWeight μ) f) ^ 2 +
      normSq (piWeight μ) (firstLevelSum μ f) + normSq (piWeight μ) (higherPart μ f) := by
  calc
    normSq (piWeight μ) f = normSq (piWeight μ)
        (fun x => (mean (piWeight μ) f + firstLevelSum μ f x) + higherPart μ f x) :=
      congrArg (normSq (piWeight μ)) (eq_mean_add_firstLevelSum_add_higherPart μ f)
    _ = _ := by
      rw [normSq_add, normSq_add, normSq_const (isProbabilityWeight_pi hμ),
        inner_add_left, inner_const_left, inner_const_left, mean_firstLevelSum hμ,
        mean_higherPart hμ, inner_firstLevelSum_higherPart hμ]
      ring

theorem inner_firstLevelSum {μ : ∀ i, X i → ℝ}
    (hμ : ∀ i, Palette.IsProbabilityWeight (μ i)) (f : (∀ i, X i) → ℝ) :
    inner (piWeight μ) f (firstLevelSum μ f) = normSq (piWeight μ) (firstLevelSum μ f) := by
  calc
    inner (piWeight μ) f (firstLevelSum μ f) = inner (piWeight μ)
        (fun x => (mean (piWeight μ) f + firstLevelSum μ f x) + higherPart μ f x)
        (firstLevelSum μ f) := by
      exact congrArg (fun g => inner (piWeight μ) g (firstLevelSum μ f))
        (eq_mean_add_firstLevelSum_add_higherPart μ f)
    _ = _ := by
      rw [inner_add_left, inner_add_left, inner_const_left, mean_firstLevelSum hμ,
        inner_self, inner_higherPart_firstLevelSum hμ]
      ring

theorem coordinateMean_nonneg {μ : ∀ i, X i → ℝ}
    (hμ : ∀ i x, 0 ≤ μ i x) {f : (∀ i, X i) → ℝ} (hf : ∀ x, 0 ≤ f x)
    (i : ι) (a : X i) : 0 ≤ coordinateMean μ f i a :=
  Finset.sum_nonneg fun x _ => mul_nonneg (piWeight_nonneg hμ x) (hf _)

theorem coordinateMean_le {μ : ∀ i, X i → ℝ}
    (hμ : ∀ i, Palette.IsProbabilityWeight (μ i))
    {f : (∀ i, X i) → ℝ} {b : ℝ} (hf : ∀ x, f x ≤ b) (i : ι) (a : X i) :
    coordinateMean μ f i a ≤ b := by
  calc
    coordinateMean μ f i a ≤ mean (piWeight μ) (fun _ => b) :=
      Finset.sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_left (hf _) (piWeight_nonneg (fun j => (hμ j).1) x)
    _ = b := mean_const (isProbabilityWeight_pi hμ) b

theorem firstLevel_abs_le {μ : ∀ i, X i → ℝ}
    (hμ : ∀ i, Palette.IsProbabilityWeight (μ i))
    {f : (∀ i, X i) → ℝ} {M : ℝ} (hf : ∀ x, 0 ≤ f x)
    (hmean : mean (piWeight μ) f ≤ M)
    (hsections : ∀ i a, coordinateMean μ f i a ≤ M) (i : ι) (a : X i) :
    |firstLevel μ f i a| ≤ M := by
  have h0 : 0 ≤ mean (piWeight μ) f :=
    Finset.sum_nonneg fun x _ => mul_nonneg (piWeight_nonneg (fun j => (hμ j).1) x) (hf x)
  have hs0 := coordinateMean_nonneg (fun j => (hμ j).1) hf i a
  have hs := hsections i a
  rw [firstLevel, abs_le]
  constructor <;> linarith

end SingletonTransfer.WeightedKernel
