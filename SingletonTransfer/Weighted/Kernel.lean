module

public import SingletonTransfer.Palette.Weight
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Finite weighted kernels and the Schur estimate

The operator and its squared L² norm are actual finite sums. The Schur bound
and preservation of constants and means are proved directly from row and
column masses; no spectral or transport statement is assumed.
-/

@[expose] public section

namespace SingletonTransfer.WeightedKernel

open scoped BigOperators

universe u
variable {X : Type u} [Fintype X]

def mean (μ f : X → ℝ) : ℝ := ∑ x, μ x * f x

def normSq (μ f : X → ℝ) : ℝ := ∑ x, μ x * (f x) ^ 2

def apply (μ : X → ℝ) (K : X → X → ℝ) (f : X → ℝ) (x : X) : ℝ :=
  ∑ y, μ y * K x y * f y

def rowMass (μ : X → ℝ) (K : X → X → ℝ) (x : X) : ℝ :=
  ∑ y, μ y * K x y

def columnMass (μ : X → ℝ) (K : X → X → ℝ) (y : X) : ℝ :=
  ∑ x, μ x * K x y

def DoublyStochastic (μ : X → ℝ) (K : X → X → ℝ) : Prop :=
  (∀ x, rowMass μ K x = 1) ∧ ∀ y, columnMass μ K y = 1

def Supported (G : X → X → Prop) (K : X → X → ℝ) : Prop :=
  ∀ x y, ¬ G x y → K x y = 0

/-- A squared formulation of the operator bound on functions of mean zero. -/
def MeanZeroBound (μ : X → ℝ) (K : X → X → ℝ) (ρ : ℝ) : Prop :=
  ∀ f, mean μ f = 0 → normSq μ (apply μ K f) ≤ ρ ^ 2 * normSq μ f

theorem normSq_nonneg {μ : X → ℝ} (hμ : ∀ x, 0 ≤ μ x) (f : X → ℝ) :
    0 ≤ normSq μ f :=
  Finset.sum_nonneg fun x _ => mul_nonneg (hμ x) (sq_nonneg _)

theorem normSq_smul (μ f : X → ℝ) (c : ℝ) :
    normSq μ (fun x => c * f x) = c ^ 2 * normSq μ f := by
  unfold normSq
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  ring

/-- The weighted Cauchy--Schwarz inequality, in squared form. -/
theorem weighted_sum_sq_le {a : X → ℝ} (ha : ∀ x, 0 ≤ a x) (f : X → ℝ) :
    (∑ x, a x * f x) ^ 2 ≤ (∑ x, a x) * ∑ x, a x * (f x) ^ 2 := by
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
  · intro x _
    exact ha x
  · intro x _
    exact mul_nonneg (ha x) (sq_nonneg _)
  · intro x _
    nlinarith [sq_nonneg (a x * f x)]

/-- The finite weighted Schur estimate from nonnegative row and column bounds. -/
theorem schur_bound {μ : X → ℝ} {K : X → X → ℝ} {R C : ℝ}
    (hμ : ∀ x, 0 ≤ μ x) (hK : ∀ x y, 0 ≤ K x y) (hR : 0 ≤ R)
    (hrow : ∀ x, rowMass μ K x ≤ R) (hcol : ∀ y, columnMass μ K y ≤ C)
    (f : X → ℝ) :
    normSq μ (apply μ K f) ≤ R * C * normSq μ f := by
  have hpoint (x : X) : (apply μ K f x) ^ 2 ≤
      R * ∑ y, μ y * K x y * (f y) ^ 2 := by
    exact (weighted_sum_sq_le (fun y => mul_nonneg (hμ y) (hK x y)) f).trans
      (mul_le_mul_of_nonneg_right (hrow x)
        (Finset.sum_nonneg fun y _ =>
          mul_nonneg (mul_nonneg (hμ y) (hK x y)) (sq_nonneg _)))
  calc
    normSq μ (apply μ K f) ≤
        ∑ x, μ x * (R * ∑ y, μ y * K x y * (f y) ^ 2) :=
      Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hpoint x) (hμ x)
    _ = R * ∑ y, μ y * (f y) ^ 2 * columnMass μ K y := by
      simp only [columnMass, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ ≤ R * ∑ y, μ y * (f y) ^ 2 * C := by
      apply mul_le_mul_of_nonneg_left _ hR
      apply Finset.sum_le_sum
      intro y _
      exact mul_le_mul_of_nonneg_left (hcol y) (mul_nonneg (hμ y) (sq_nonneg _))
    _ = R * C * normSq μ f := by
      rw [← Finset.sum_mul]
      unfold normSq
      ring

theorem DoublyStochastic.apply_one {μ : X → ℝ} {K : X → X → ℝ}
    (hK : DoublyStochastic μ K) (x : X) : apply μ K (fun _ => 1) x = 1 := by
  simpa [apply, rowMass] using hK.1 x

theorem mean_apply (μ : X → ℝ) (K : X → X → ℝ) (f : X → ℝ) :
    mean μ (apply μ K f) = ∑ y, μ y * f y * columnMass μ K y := by
  simp only [mean, apply, columnMass, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem DoublyStochastic.mean_apply {μ : X → ℝ} {K : X → X → ℝ}
    (hK : DoublyStochastic μ K) (f : X → ℝ) :
    mean μ (apply μ K f) = mean μ f := by
  rw [SingletonTransfer.WeightedKernel.mean_apply]
  simp only [hK.2, mul_one, mean]

theorem DoublyStochastic.normSq_apply_le {μ : X → ℝ} {K : X → X → ℝ}
    (hK : DoublyStochastic μ K) (hμ : ∀ x, 0 ≤ μ x)
    (hpos : ∀ x y, 0 ≤ K x y) (f : X → ℝ) :
    normSq μ (apply μ K f) ≤ normSq μ f := by
  simpa using schur_bound hμ hpos zero_le_one (fun x => (hK.1 x).le)
    (fun y => (hK.2 y).le) f

/-- A useful weighted Young inequality, avoiding square roots. -/
theorem normSq_add_le {μ : X → ℝ} (hμ : ∀ x, 0 ≤ μ x) (f g : X → ℝ) :
    normSq μ (fun x => f x + g x) ≤
      3 * normSq μ f + (3 / 2 : ℝ) * normSq μ g := by
  simp only [normSq, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  have h : (f x + g x) ^ 2 ≤ 3 * (f x) ^ 2 + (3 / 2 : ℝ) * (g x) ^ 2 := by
    nlinarith [sq_nonneg (2 * f x - g x)]
  have hm := mul_le_mul_of_nonneg_left h (hμ x)
  nlinarith

end SingletonTransfer.WeightedKernel
