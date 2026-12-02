module

public import SingletonTransfer.Weighted.RootPartitionConcentration

/-! # Root concentration using only the original capacity `q r < 1`

The heavy threshold is `η r`. The light mass is bounded directly by `η`,
and the excess `q ξ` is retained in the deficit calculation. In particular,
there is no strengthened capacity assumption involving `r + ξ`.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.RootPartition

open Finset WeightedKernel
open scoped BigOperators

universe u v w

attribute [local instance] Classical.propDecidable

variable {I : Type u} {X : Type v} {R : Type w}
  [Fintype I] [DecidableEq I] [Nonempty I] [Fintype X] [DecidableEq X]
  [Fintype R] [DecidableEq R]

theorem exists_manuscript_concentrated_root_coordinate
    (χ : (I → X) → Option R) {μ : X → ℝ} (hμ : Palette.IsProbabilityWeight μ)
    {r ξ η : ℝ} (hr : 0 < r) (hξ : 0 ≤ ξ) (hη : 0 < η)
    (hroot : (Fintype.card R : ℝ) * r < 1)
    (herror : (Fintype.card R : ℝ) * ξ ≤ η / 100)
    (hηsmall : 3 * η < 1 / 4)
    (hs : ∀ l, mass (piWeight (fun _ : I => μ)) (fiber χ l) ≤ r + ξ)
    (hclosure : ∀ l, η * r ≤ mass (piWeight (fun _ : I => μ)) (fiber χ l) →
      ∃ (i : I) (D : Finset X), mass μ D ≤ r ∧
        ∀ a, a ∉ D → coordinateMean (fun _ : I => μ) (indicator (fiber χ l)) i a ≤ ξ)
    (hdata : mass (piWeight (fun _ : I => μ)) (data χ) ≤ η)
    (hsmall : 4 * ξ < 3 * r / 50) :
    ∃ (j : I) (L : Finset R),
      ((Lᶜ).card : ℝ) * r < 107 * η ∧
      (∀ l ∈ L, 9 * r / 10 < mass μ (largeSection χ μ j l)) ∧
      ∀ l l', l ≠ l' → Disjoint (largeSection χ μ j l) (largeSection χ μ j l') := by
  classical
  let ω := piWeight (fun _ : I => μ)
  let s (l : R) := mass ω (fiber χ l)
  let w := mass ω (data χ)
  let H := univ.filter (fun l => η * r ≤ s l)
  have hω : Palette.IsProbabilityWeight ω := isProbabilityWeight_pi (fun _ => hμ)
  have hsum : ∑ l, s l = 1 - w := by
    have hh := data_mass_add_root_masses χ hω
    change w + ∑ l, s l = 1 at hh
    linarith only [hh]
  have hchoice (l : R) : ∃ (i : I) (D : Finset X),
      l ∈ H → mass μ D ≤ r ∧
        ∀ a, a ∉ D → coordinateMean (fun _ : I => μ) (indicator (fiber χ l)) i a ≤ ξ := by
    by_cases hl : l ∈ H
    · obtain ⟨i, D, hD, hout⟩ := hclosure l (mem_filter.mp hl).2
      exact ⟨i, D, fun _ => ⟨hD, hout⟩⟩
    · exact ⟨Classical.choice ‹Nonempty I›, ∅, fun h => (hl h).elim⟩
  choose c D hD using hchoice
  let A := groupCylinders H c D
  let b (i : I) := mass μ (A i)
  have hDc (l : R) (hl : l ∈ H) : mass μ (D l) ≤ r := (hD l hl).1
  have hb0 (i : I) : 0 ≤ b i := mass_nonneg hμ.1 _
  have hbs : ∑ i, b i < 1 := by
    have hh := sum_mass_groupCylinders_le hμ.1 H c D hDc
    have hcard := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ H) :
      (H.card : ℝ) ≤ Fintype.card R) hr.le
    exact (hh.trans hcard).trans_lt hroot
  have hlight : ∑ l ∈ Hᶜ, s l < η := by
    have hp (l : R) (hl : l ∈ Hᶜ) : s l ≤ η * r := by
      have hh := mem_compl.mp hl
      exact le_of_lt (lt_of_not_ge (fun h => hh (mem_filter.mpr ⟨mem_univ _, h⟩)))
    have hsumL : (∑ l ∈ Hᶜ, s l) ≤ ((Hᶜ).card : ℝ) * (η * r) := by
      simpa only [sum_const, nsmul_eq_mul] using sum_le_sum hp
    have hcard := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ Hᶜ) :
      ((Hᶜ).card : ℝ) ≤ Fintype.card R) (mul_nonneg hη.le hr.le)
    have hmul := mul_lt_mul_of_pos_left hroot hη
    nlinarith only [hsumL, hcard, hmul]
  have hprod : ∏ i, (1 - b i) ≤ 3 * η := by
    have hc := grouped_cylinders_uncovered_mass hμ χ H c D hξ (fun l hl => (hD l hl).2)
    have he := mass_compl_eq_one_sub hω (coordinateSliceUnion A)
    have hu := mass_coordinateSliceUnion (fun _ : I => hμ) A
    have hcount := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ H) :
      (H.card : ℝ) ≤ Fintype.card R) hξ
    change mass ω (coordinateSliceUnion A)ᶜ ≤ w + (∑ l ∈ Hᶜ, s l) + (H.card : ℝ) * ξ at hc
    change mass ω (coordinateSliceUnion A) = 1 - ∏ i, (1 - b i) at hu
    change w ≤ η at hdata
    linarith only [hc, he, hu, hcount, hlight, hdata, herror, hη]
  obtain ⟨j, _, hgap⟩ := CoordinateBudget.exists_coordinate_of_small_product b hb0 hbs hprod hηsmall
  let P := groupRoots H c j
  let L := P.filter (fun l => 99 * r / 100 ≤ s l)
  have hprimary : ((Pᶜ).card : ℝ) * r < 6 * η := by
    have hj := mass_groupCylinders_le hμ.1 H c D hDc j
    change b j ≤ (P.card : ℝ) * r at hj
    rw [card_compl, Nat.cast_sub (card_le_univ P)]
    nlinarith only [hj, hroot, hgap]
  let B := univ.filter (fun l => s l < 99 * r / 100)
  have hB : (B.card : ℝ) * r < 101 * η := by
    have hpoint (l : R) (hl : l ∈ B) : r / 100 ≤ r + ξ - s l := by
      have hh := (mem_filter.mp hl).2
      linarith only [hh, hξ]
    have hsumB : (B.card : ℝ) * (r / 100) ≤ ∑ l ∈ B, (r + ξ - s l) := by
      simpa only [sum_const, nsmul_eq_mul] using sum_le_sum hpoint
    have htotal : (∑ l, (r + ξ - s l)) < w + (Fintype.card R : ℝ) * ξ := by
      rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, hsum]
      nlinarith only [hroot]
    have hsub := sum_le_sum_of_subset_of_nonneg (subset_univ B)
      (fun l _ _ => sub_nonneg.mpr (hs l))
    change (∑ l ∈ B, (r + ξ - s l)) ≤ ∑ l, (r + ξ - s l) at hsub
    change w ≤ η at hdata
    linarith only [hsumB, hsub, htotal, hdata, herror]
  have hsub : Lᶜ ⊆ Pᶜ ∪ B := by
    intro l hl
    have hn := mem_compl.mp hl
    by_cases hlP : l ∈ P
    · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨mem_univ _, lt_of_not_ge
        (fun h => hn (mem_filter.mpr ⟨hlP, h⟩))⟩))
    · exact mem_union.mpr (Or.inl (mem_compl.mpr hlP))
  have hcard : ((Lᶜ).card : ℝ) ≤ ((Pᶜ).card : ℝ) + B.card := by
    exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
  refine ⟨j, L, ?_, ?_, ?_⟩
  · have hh := mul_le_mul_of_nonneg_right hcard hr.le
    nlinarith only [hh, hprimary, hB]
  · intro l hl
    obtain ⟨hlP, hlmass⟩ := mem_filter.mp hl
    obtain ⟨hlH, hlj⟩ := mem_filter.mp hlP
    have hp1 (a : X) : coordinateMean (fun _ : I => μ) (indicator (fiber χ l)) j a ≤ 1 :=
      coordinateMean_le (fun _ => hμ) (fun x => by unfold indicator; split_ifs <;> norm_num) j a
    have hm : mean μ (coordinateMean (fun _ : I => μ) (indicator (fiber χ l)) j) = s l := by
      rw [mean_coordinateMean (fun _ => hμ), mean_indicator]
    apply large_section_mass_gt hμ _ hp1 (D l) hξ (hD l hlH).1
    · intro a ha
      have hh := (hD l hlH).2 a ha
      rwa [hlj] at hh
    · rwa [hm]
    · exact hsmall
  · intro l l' hll'
    exact large_sections_disjoint
      (fun l a => coordinateMean (fun _ : I => μ) (indicator (fiber χ l)) j a)
      (fun l a => coordinateMean_nonneg (fun _ => hμ.1)
        (fun x => by unfold indicator; split_ifs <;> norm_num) j a)
      (root_sections_sum_le χ (fun _ => hμ) j) hll'

end SingletonTransfer.RootPartition
