module

public import SingletonTransfer.Weighted.IndependentMarginals

/-!
# Exact finite rounding of fractional coordinate tests

Independent Bernoulli membership choices express every product of bounded
coordinate functions as an average of actual box indicators. This finite
identity supplies the product-cut extension without an integration oracle.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.WeightedKernel

open scoped BigOperators

universe u v
attribute [local instance] Classical.propDecidable

def bernoulliWeight (p : ℝ) (b : Bool) : ℝ := if b then p else 1-p

theorem isProbabilityWeight_bernoulli {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    Palette.IsProbabilityWeight (bernoulliWeight p) := by
  constructor
  · intro b
    cases b <;> simp only [bernoulliWeight, Bool.false_eq_true, ite_false, ite_true]
    · exact sub_nonneg.mpr hp.2
    · exact hp.1
  · simp only [Fintype.sum_bool, bernoulliWeight, Bool.false_eq_true, ite_false, ite_true]
    ring

variable {J : Type u} {X : J → Type v} [Fintype J] [DecidableEq J]
  [∀ i, Fintype (X i)]

theorem mean_pi_product (μ g : ∀ i, X i → ℝ) :
    mean (piWeight μ) (fun x => ∏ i, g i (x i)) = ∏ i, mean (μ i) (g i) := by
  simp only [mean, piWeight, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i x => μ i x * g i x)).symm

/-- Actual random coordinate sets, with each membership bit explicit. -/
def roundedBox (σ : ∀ i, X i → Bool) : ∀ i, Finset (X i) :=
  fun i => Finset.univ.filter fun x => σ i x = true

def roundingWeight (g : ∀ i, X i → ℝ) : (∀ i, X i → Bool) → ℝ :=
  piWeight (fun i => piWeight (fun x => bernoulliWeight (g i x)))

theorem isProbabilityWeight_rounding {g : ∀ i, X i → ℝ}
    (hg : ∀ i x, g i x ∈ Set.Icc (0 : ℝ) 1) :
    Palette.IsProbabilityWeight (roundingWeight g) :=
  isProbabilityWeight_pi fun i => isProbabilityWeight_pi fun x =>
    isProbabilityWeight_bernoulli (hg i x)

theorem mean_roundedBox_indicator {g : ∀ i, X i → ℝ}
    (hg : ∀ i x, g i x ∈ Set.Icc (0 : ℝ) 1) (x : ∀ i, X i) :
    mean (roundingWeight g) (fun σ => indicator (Fintype.piFinset (roundedBox σ)) x) =
      ∏ i, g i (x i) := by
  have hpoint (σ : ∀ i, X i → Bool) :
      indicator (Fintype.piFinset (roundedBox σ)) x =
        ∏ i, (if σ i (x i) = true then (1 : ℝ) else 0) := by
    simp only [indicator, Fintype.mem_piFinset, roundedBox, Finset.mem_filter,
      Finset.mem_univ, true_and, Fintype.prod_ite_zero, Finset.prod_const_one]
  simp_rw [hpoint]
  rw [roundingWeight]
  rw [mean_pi_product (fun i => piWeight (fun y => bernoulliWeight (g i y)))
    (fun i (σ : X i → Bool) => if σ (x i) = true then (1 : ℝ) else 0)]
  apply Finset.prod_congr rfl
  intro i _
  rw [mean_coordinate_lift (fun y => isProbabilityWeight_bernoulli (hg i y))
    (x i) (fun b => if b = true then (1 : ℝ) else 0)]
  simp only [mean, Fintype.sum_bool, bernoulliWeight, Bool.false_eq_true,
    ite_false, ite_true, mul_zero, mul_one, add_zero]

theorem inner_eq_mean_mul (μ f g : (∀ i, X i) → ℝ) :
    inner μ f g = mean μ (fun x => f x * g x) := by
  simp only [inner, mean, mul_assoc]

/-- Every fractional product test is exactly a probability average of
actual rectangular tests. -/
theorem inner_product_rounding (μ : (∀ i, X i) → ℝ)
    (f : (∀ i, X i) → ℝ) {g : ∀ i, X i → ℝ}
    (hg : ∀ i x, g i x ∈ Set.Icc (0 : ℝ) 1) :
    inner μ f (fun x => ∏ i, g i (x i)) =
      mean (roundingWeight g) (fun σ =>
        inner μ f (indicator (Fintype.piFinset (roundedBox σ)))) := by
  simp only [inner_eq_mean_mul]
  rw [mean_swap]
  apply Finset.sum_congr rfl
  intro x _
  change μ x * (f x * ∏ i, g i (x i)) = μ x *
    mean (roundingWeight g) (fun σ => f x * indicator (Fintype.piFinset (roundedBox σ)) x)
  rw [mean_const_mul, mean_roundedBox_indicator hg x]

end SingletonTransfer.WeightedKernel
