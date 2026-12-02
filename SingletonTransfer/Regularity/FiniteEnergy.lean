module

public import SingletonTransfer.Weighted.AlignedSampling
public import SingletonTransfer.Weighted.BoxMean

/-!
# Finite weighted conditional averages

A finite label function represents a partition, including unused labels.
Conditional averages are actual weighted fiber sums divided by fiber mass.
Zero-mass cells have average zero. The weighted pairing identity is proved
directly from these finite sums, including zero-mass cells.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

open scoped BigOperators
open WeightedKernel

universe u v w

attribute [local instance] Classical.propDecidable

variable {X : Type u} {A : Type v} [Fintype X]

/-- The total weight of one labelled cell. -/
def cellMass (μ : X → ℝ) (p : X → A) : A → ℝ := Palette.pushWeight p μ

/-- The weighted sum of a function on one labelled cell. -/
def cellTotal (μ : X → ℝ) (p : X → A) (f : X → ℝ) : A → ℝ :=
  Palette.pushWeight p (fun x => μ x * f x)

/-- The weighted average on a cell, with value zero on a zero-mass cell. -/
def cellAverage (μ : X → ℝ) (p : X → A) (f : X → ℝ) (a : A) : ℝ :=
  cellTotal μ p f a / cellMass μ p a

/-- Pull the cell averages back to the original finite probability space. -/
def conditionalAverage (μ : X → ℝ) (p : X → A) (f : X → ℝ) : X → ℝ :=
  fun x => cellAverage μ p f (p x)

/-- The energy of the actual conditional average. -/
def partitionEnergy (μ : X → ℝ) (p : X → A) (f : X → ℝ) : ℝ :=
  normSq μ (conditionalAverage μ p f)

theorem cellMass_nonneg {μ : X → ℝ} (hμ : ∀ x, 0 ≤ μ x)
    (p : X → A) (a : A) : 0 ≤ cellMass μ p a :=
  Palette.pushWeight_nonneg p hμ a

/-- A zero-mass cell has zero weighted total for every function. -/
theorem cellTotal_eq_zero_of_mass_eq_zero {μ : X → ℝ}
    (hμ : ∀ x, 0 ≤ μ x) (p : X → A) (f : X → ℝ) (a : A)
    (ha : cellMass μ p a = 0) : cellTotal μ p f a = 0 := by
  classical
  have hsum : (∑ x ∈ Finset.univ.filter (fun x => p x = a), μ x) = 0 := ha
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg
    (fun x (_ : x ∈ Finset.univ.filter (fun x => p x = a)) => hμ x)).mp hsum
  exact Finset.sum_eq_zero fun x hx => by
    change μ x * f x = 0
    rw [hzero x hx, zero_mul]

/-- Multiplying a conditional average by its mass recovers the true total. -/
theorem cellMass_mul_average {μ : X → ℝ} (hμ : ∀ x, 0 ≤ μ x)
    (p : X → A) (f : X → ℝ) (a : A) :
    cellMass μ p a * cellAverage μ p f a = cellTotal μ p f a := by
  by_cases ha : cellMass μ p a = 0
  · rw [ha, zero_mul, cellTotal_eq_zero_of_mass_eq_zero hμ p f a ha]
  · exact mul_div_cancel₀ _ ha

/-- Conditional averaging preserves pairings with every cell-constant function. -/
theorem conditionalAverage_pairing [Fintype A] {μ : X → ℝ} (hμ : ∀ x, 0 ≤ μ x)
    (p : X → A) (f : X → ℝ) (g : A → ℝ) :
    inner μ (conditionalAverage μ p f) (g ∘ p) = inner μ f (g ∘ p) := by
  have hleft := mean_pushWeight p μ (fun a => cellAverage μ p f a * g a)
  have hright := mean_pushWeight p (fun x => μ x * f x) g
  have hcell : mean (Palette.pushWeight p μ)
      (fun a => cellAverage μ p f a * g a) =
      mean (Palette.pushWeight p (fun x => μ x * f x)) g := by
    apply Finset.sum_congr rfl
    intro a _
    change cellMass μ p a * (cellAverage μ p f a * g a) = cellTotal μ p f a * g a
    rw [← mul_assoc, cellMass_mul_average hμ]
  simpa only [inner, mean, conditionalAverage, Function.comp_apply, mul_assoc] using
    hleft.symm.trans (hcell.trans hright)

/-- The averaging error is orthogonal to every cell-constant function. -/
theorem conditionalAverage_orthogonal [Fintype A] {μ : X → ℝ} (hμ : ∀ x, 0 ≤ μ x)
    (p : X → A) (f : X → ℝ) (g : A → ℝ) :
    inner μ (fun x => f x - conditionalAverage μ p f x) (g ∘ p) = 0 := by
  have h := conditionalAverage_pairing hμ p f g
  simpa only [inner, mul_sub, sub_mul, Finset.sum_sub_distrib, h, sub_self]
    using sub_eq_zero.mpr h.symm

theorem cellAverage_nonneg {μ f : X → ℝ} (hμ : ∀ x, 0 ≤ μ x)
    (hf : ∀ x, 0 ≤ f x) (p : X → A) (a : A) :
    0 ≤ cellAverage μ p f a :=
  div_nonneg (Palette.pushWeight_nonneg p (fun x => mul_nonneg (hμ x) (hf x)) a)
    (cellMass_nonneg hμ p a)

theorem cellAverage_le_one {μ f : X → ℝ} (hμ : ∀ x, 0 ≤ μ x)
    (hf : ∀ x, f x ≤ 1) (p : X → A) (a : A) :
    cellAverage μ p f a ≤ 1 := by
  have ht : cellTotal μ p f a ≤ cellMass μ p a := by
    apply Finset.sum_le_sum
    intro x _
    exact mul_le_of_le_one_right (hμ x) (hf x)
  by_cases ha : cellMass μ p a = 0
  · simp only [cellAverage, ha, div_zero]
    norm_num
  · exact (div_le_one (lt_of_le_of_ne (cellMass_nonneg hμ p a) (Ne.symm ha))).mpr ht

theorem conditionalAverage_mem_Icc {μ f : X → ℝ} (hμ : ∀ x, 0 ≤ μ x)
    (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) (p : X → A) (x : X) :
    conditionalAverage μ p f x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨cellAverage_nonneg hμ (fun y => (hf y).1) p (p x),
    cellAverage_le_one hμ (fun y => (hf y).2) p (p x)⟩

theorem partitionEnergy_nonneg {μ : X → ℝ} (hμ : ∀ x, 0 ≤ μ x)
    (p : X → A) (f : X → ℝ) : 0 ≤ partitionEnergy μ p f :=
  normSq_nonneg hμ _

/-- For probability weights and a `[0,1]`-valued function, energy is at most one. -/
theorem partitionEnergy_le_one {μ f : X → ℝ}
    (hμ : Palette.IsProbabilityWeight μ) (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    (p : X → A) : partitionEnergy μ p f ≤ 1 := by
  calc
    _ ≤ ∑ x, μ x := by
      apply Finset.sum_le_sum
      intro x _
      have hx := conditionalAverage_mem_Icc hμ.1 hf p x
      exact mul_le_of_le_one_right (hμ.1 x) (by nlinarith [hx.1, hx.2])
    _ = 1 := hμ.2

end SingletonTransfer.Regularity
