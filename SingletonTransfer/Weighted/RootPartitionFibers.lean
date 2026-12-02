module

public import SingletonTransfer.Weighted.DenseSamples
public import Mathlib.Algebra.BigOperators.Option

/-! # Literal root fibers, data fibers, and their coordinate sections -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.RootPartition

open Finset WeightedKernel
open scoped BigOperators

universe u v w

attribute [local instance] Classical.propDecidable

section Fibers

variable {V : Type u} {R : Type v} [Fintype V] [Fintype R] [DecidableEq R]

def fiber (χ : V → Option R) (l : R) : Finset V := univ.filter (fun x => χ x = some l)

def data (χ : V → Option R) : Finset V := univ.filter (fun x => χ x = none)

omit [Fintype R] in
@[simp] theorem mem_fiber (χ : V → Option R) (l : R) (x : V) : x ∈ fiber χ l ↔ χ x = some l := by
  simp only [fiber, mem_filter, mem_univ, true_and]

omit [Fintype R] [DecidableEq R] in
@[simp] theorem mem_data (χ : V → Option R) (x : V) : x ∈ data χ ↔ χ x = none := by
  simp only [data, mem_filter, mem_univ, true_and]

theorem data_mass_add_root_masses (χ : V → Option R) {μ : V → ℝ}
    (hμ : Palette.IsProbabilityWeight μ) :
    mass μ (data χ) + ∑ l, mass μ (fiber χ l) = 1 := by
  have h := sum_mass_fibers μ univ χ
  simpa only [Fintype.sum_option, mass, hμ.2, fiber, data] using h

theorem root_indicator_sum_le (χ : V → Option R) (x : V) :
    ∑ l, indicator (fiber χ l) x ≤ 1 := by
  cases hx : χ x with
  | none => simp only [indicator, mem_fiber, hx, reduceCtorEq, ite_false, sum_const_zero, zero_le_one]
  | some l => simp only [indicator, mem_fiber, hx, Option.some.injEq]; simp

end Fibers

section Sections

variable {I : Type u} {X : I → Type v} {R : Type w}
  [Fintype I] [DecidableEq I] [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
  [Fintype R] [DecidableEq R]

omit [∀ i, DecidableEq (X i)] in
theorem root_sections_sum_le (χ : (∀ i, X i) → Option R) {μ : ∀ i, X i → ℝ}
    (hμ : ∀ i, Palette.IsProbabilityWeight (μ i)) (i : I) (a : X i) :
    ∑ l, coordinateMean μ (indicator (fiber χ l)) i a ≤ 1 := by
  rw [← coordinateMean_sum]
  exact coordinateMean_le hμ (root_indicator_sum_le χ) i a

theorem mass_off_cylinder_le (F : Finset (∀ i, X i)) {μ : ∀ i, X i → ℝ}
    (hμ : ∀ i, Palette.IsProbabilityWeight (μ i)) (i : I) (D : Finset (X i)) {ξ : ℝ}
    (hξ : 0 ≤ ξ) (hout : ∀ a, a ∉ D → coordinateMean μ (indicator F) i a ≤ ξ) :
    mass (piWeight μ) (F.filter (fun x => x i ∉ D)) ≤ ξ := by
  rw [mass_eq_sum_coordinateSection hμ _ i]
  calc
    _ ≤ ∑ a, μ i a * ξ := by
      apply sum_le_sum
      intro a _
      apply mul_le_mul_of_nonneg_left _ ((hμ i).1 a)
      by_cases ha : a ∈ D
      · have he : coordinateSection (F.filter (fun x => x i ∉ D)) i a = ∅ := by
          ext z
          simp only [mem_coordinateSection, mem_filter, Equiv.piSplitAt_symm_apply, dite_true,
            ha, not_true_eq_false, and_false, notMem_empty]
        simpa only [he, mass, sum_empty] using hξ
      · have hsub := coordinateSection_mono (filter_subset (fun x => x i ∉ D) F) i a
        have hle := mass_mono (isProbabilityWeight_pi (fun j : {j : I // j ≠ i} => hμ j.val)).1 hsub
        rw [mass_coordinateSection hμ F i a] at hle
        exact hle.trans (hout a ha)
    _ = ξ := by rw [← Finset.sum_mul, (hμ i).2, one_mul]

end Sections

end SingletonTransfer.RootPartition
