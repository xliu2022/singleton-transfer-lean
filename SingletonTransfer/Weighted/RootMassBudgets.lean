module

public import SingletonTransfer.Weighted.SetSections

/-! # Actual total, light-root, and exceptional-root mass budgets -/

@[expose] public section

namespace SingletonTransfer.WeightedKernel

open Finset
open scoped BigOperators

variable {R : Type*} [Fintype R] [DecidableEq R]

omit [DecidableEq R] in
theorem root_total_deficit_lt (s : R → ℝ) {b w : ℝ}
    (hsum : ∑ l, s l = 1 - w) (hcap : (Fintype.card R : ℝ) * b < 1) :
    ∑ l, (b - s l) < w := by
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, hsum]
  linarith only [hcap]

omit [DecidableEq R] in
theorem light_root_mass_lt (s : R → ℝ) {r b w : ℝ}
    (hs : ∀ l, s l ≤ b) (hrb : r ≤ b)
    (hsum : ∑ l, s l = 1 - w) (hcap : (Fintype.card R : ℝ) * b < 1) :
    ∑ l ∈ univ.filter (fun l => s l < r / 2), s l < w := by
  have hpoint (l : R) (hl : l ∈ univ.filter (fun l => s l < r / 2)) : s l ≤ b - s l := by
    have hh := (mem_filter.mp hl).2
    linarith only [hh, hrb]
  exact ((sum_le_sum hpoint).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun l _ _ => sub_nonneg.mpr (hs l)))).trans_lt (root_total_deficit_lt s hsum hcap)

omit [DecidableEq R] in
theorem nonregular_root_count_mul_lt (s : R → ℝ) {r b w : ℝ}
    (hs : ∀ l, s l ≤ b) (hrb : r ≤ b)
    (hsum : ∑ l, s l = 1 - w) (hcap : (Fintype.card R : ℝ) * b < 1) :
    ((univ.filter (fun l => s l < 99 * r / 100)).card : ℝ) * r < 100 * w := by
  let B := univ.filter (fun l => s l < 99 * r / 100)
  have hpoint (l : R) (hl : l ∈ B) : r / 100 ≤ b - s l := by
    have hh := (mem_filter.mp hl).2
    linarith only [hh, hrb]
  have hsumB : (B.card : ℝ) * (r / 100) ≤ ∑ l ∈ B, (b - s l) := by
    simpa only [sum_const, nsmul_eq_mul] using sum_le_sum hpoint
  have hsmall : (B.card : ℝ) * (r / 100) < w :=
    (hsumB.trans (sum_le_sum_of_subset_of_nonneg (subset_univ B)
      (fun l _ _ => sub_nonneg.mpr (hs l)))).trans_lt (root_total_deficit_lt s hsum hcap)
  change (B.card : ℝ) * r < 100 * w
  linarith only [hsmall]

theorem exceptional_root_count_mul_lt (s : R → ℝ) (P : Finset R) {r b w κ : ℝ}
    (hr : 0 ≤ r) (hs : ∀ l, s l ≤ b) (hrb : r ≤ b)
    (hsum : ∑ l, s l = 1 - w) (hcap : (Fintype.card R : ℝ) * b < 1)
    (hprimary : ((Pᶜ).card : ℝ) * r < κ) :
    (((P.filter (fun l => 99 * r / 100 ≤ s l))ᶜ).card : ℝ) * r < κ + 100 * w := by
  classical
  let B := univ.filter (fun l => s l < 99 * r / 100)
  have hsub : (P.filter (fun l => 99 * r / 100 ≤ s l))ᶜ ⊆ Pᶜ ∪ B := by
    intro l hl
    have hn := mem_compl.mp hl
    by_cases hlP : l ∈ P
    · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨mem_univ _, lt_of_not_ge
        (fun h => hn (mem_filter.mpr ⟨hlP, h⟩))⟩))
    · exact mem_union.mpr (Or.inl (mem_compl.mpr hlP))
  have hcard : (((P.filter (fun l => 99 * r / 100 ≤ s l))ᶜ).card : ℝ) ≤
      ((Pᶜ).card : ℝ) + B.card := by
    exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
  have hmul := mul_le_mul_of_nonneg_right hcard hr
  have hB := nonregular_root_count_mul_lt s hs hrb hsum hcap
  change (B.card : ℝ) * r < 100 * w at hB
  nlinarith only [hmul, hprimary, hB]

end SingletonTransfer.WeightedKernel
