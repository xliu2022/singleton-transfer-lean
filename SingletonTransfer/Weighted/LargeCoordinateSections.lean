module

public import SingletonTransfer.Weighted.BoxMean
public import SingletonTransfer.Weighted.SetSections

/-! # Large coordinate sections of disjoint root fibers -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.WeightedKernel

open Finset
open scoped BigOperators

universe u v

variable {X : Type u} [Fintype X] [DecidableEq X]

theorem large_section_mass_lower {μ : X → ℝ} (hμ : Palette.IsProbabilityWeight μ)
    (p : X → ℝ) (hp1 : ∀ x, p x ≤ 1)
    (D : Finset X) {r ξ : ℝ} (hξ : 0 ≤ ξ) (hD : mass μ D ≤ r)
    (hout : ∀ x, x ∉ D → p x ≤ ξ) (hmean : 99 * r / 100 ≤ mean μ p) :
    24 * r / 25 - 4 * ξ ≤ mass μ (univ.filter (fun x => 3 / 4 ≤ p x)) := by
  let A := univ.filter (fun x => 3 / 4 ≤ p x)
  have hpoint (x : X) : p x ≤ 3 / 4 * indicator D x + 1 / 4 * indicator A x + ξ := by
    by_cases hxD : x ∈ D
    · by_cases hxA : x ∈ A
      · simp only [indicator, ite_eq_left hxD, ite_eq_left hxA, mul_one]
        linarith only [hp1 x, hξ]
      · have hx : p x < 3 / 4 := lt_of_not_ge (fun h => hxA (mem_filter.mpr ⟨mem_univ _, h⟩))
        simp only [indicator, ite_eq_left hxD, ite_eq_right hxA, mul_one, mul_zero, add_zero]
        linarith only [hx, hξ]
    · have hx := hout x hxD
      have hA : 0 ≤ indicator A x := by unfold indicator; split_ifs <;> norm_num
      simp only [indicator, ite_eq_right hxD, mul_zero, zero_add]
      change p x ≤ 1 / 4 * indicator A x + ξ
      linarith only [hx, hA]
  have h := mean_mono hμ.1 hpoint
  rw [mean_add, mean_add, mean_const_mul, mean_const_mul, mean_const hμ,
    mean_indicator, mean_indicator] at h
  change 24 * r / 25 - 4 * ξ ≤ mass μ A
  linarith only [h, hD, hmean]

theorem large_section_mass_gt {μ : X → ℝ} (hμ : Palette.IsProbabilityWeight μ)
    (p : X → ℝ) (hp1 : ∀ x, p x ≤ 1)
    (D : Finset X) {r ξ : ℝ} (hξ : 0 ≤ ξ) (hD : mass μ D ≤ r)
    (hout : ∀ x, x ∉ D → p x ≤ ξ) (hmean : 99 * r / 100 ≤ mean μ p)
    (hsmall : 4 * ξ < 3 * r / 50) :
    9 * r / 10 < mass μ (univ.filter (fun x => 3 / 4 ≤ p x)) := by
  have h := large_section_mass_lower hμ p hp1 D hξ hD hout hmean
  linarith only [h, hsmall]

omit [DecidableEq X] in
theorem large_sections_disjoint {R : Type v} [Fintype R] [DecidableEq R]
    (p : R → X → ℝ) (hp0 : ∀ l x, 0 ≤ p l x) (hsum : ∀ x, ∑ l, p l x ≤ 1)
    {l j : R} (hlj : l ≠ j) :
    Disjoint (univ.filter (fun x => 3 / 4 ≤ p l x)) (univ.filter (fun x => 3 / 4 ≤ p j x)) := by
  apply disjoint_left.mpr
  intro x hl hj
  have hl' := (mem_filter.mp hl).2
  have hj' := (mem_filter.mp hj).2
  have hsub : p l x + p j x ≤ ∑ l, p l x := by
    have h := sum_le_sum_of_subset_of_nonneg (subset_univ ({l, j} : Finset R))
      (f := fun t => p t x) (fun t _ _ => hp0 t x)
    simpa only [sum_pair hlj] using h
  linarith only [hl', hj', hsub, hsum x]

end SingletonTransfer.WeightedKernel
