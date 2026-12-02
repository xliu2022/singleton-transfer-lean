module

public import SingletonTransfer.Weighted.IndependentMarginals
public import SingletonTransfer.Weighted.FixedProductWeight
public import SingletonTransfer.Reduced.SamplingBasic
public import Mathlib.Data.Finset.Prod

/-! # Sharp collision bounds, including a prescribed uniform coordinate -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.WeightedKernel

open scoped BigOperators
open Reduced.Sampling

universe u v

attribute [local instance] Classical.propDecidable

variable {I : Type u} {X : Type v} [Fintype I] [Fintype X] [DecidableEq I]

theorem mean_noninjective_le_of_pair_bounds {ω : (I → X) → ℝ}
    (hω : ∀ t, 0 ≤ ω t) {B : ℝ}
    (hpair : ∀ i j : I, i ≠ j →
      mean ω (fun t => if t i = t j then (1 : ℝ) else 0) ≤ B) :
    mean ω (fun t => if Function.Injective t then (0 : ℝ) else 1) ≤
      ((Fintype.card I).choose 2 : ℝ) * B := by
  classical
  let : LinearOrder I := LinearOrder.lift' (Fintype.equivFin I) (Fintype.equivFin I).injective
  let pairs : Finset (I × I) := (Finset.univ ×ˢ Finset.univ).filter (fun p => p.1 < p.2)
  have hcard : pairs.card = (Fintype.card I).choose 2 := by
    simpa only [pairs, Finset.card_univ] using
      (Finset.card_product_filter_lt (s := Finset.univ (α := I)))
  have hpoint (t : I → X) :
      (if Function.Injective t then (0 : ℝ) else 1) ≤
        ∑ p ∈ pairs, if t p.1 = t p.2 then (1 : ℝ) else 0 := by
    by_cases ht : Function.Injective t
    · rw [ite_eq_left ht]
      exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    · rw [ite_eq_right ht]
      obtain ⟨i, j, he, hne⟩ := Function.not_injective_iff.mp ht
      rcases lt_or_gt_of_ne hne with hij | hji
      · have hp : (i, j) ∈ pairs := by simp only [pairs, Finset.mem_filter,
          Finset.mem_product, Finset.mem_univ, and_self, hij]
        simpa only [he, ite_true] using
          Finset.single_le_sum (fun p (_ : p ∈ pairs) =>
            show 0 ≤ (if t p.1 = t p.2 then (1 : ℝ) else 0) by split_ifs <;> norm_num) hp
      · have hp : (j, i) ∈ pairs := by simp only [pairs, Finset.mem_filter,
          Finset.mem_product, Finset.mem_univ, and_self, hji]
        simpa only [he, ite_true] using
          Finset.single_le_sum (fun p (_ : p ∈ pairs) =>
            show 0 ≤ (if t p.1 = t p.2 then (1 : ℝ) else 0) by split_ifs <;> norm_num) hp
  calc
    _ ≤ mean ω (fun t => ∑ p ∈ pairs, if t p.1 = t p.2 then (1 : ℝ) else 0) :=
      mean_mono hω hpoint
    _ = ∑ p ∈ pairs, mean ω (fun t => if t p.1 = t p.2 then (1 : ℝ) else 0) := by
      simp only [mean, Finset.mul_sum]
      rw [Finset.sum_comm]
    _ ≤ ∑ _p ∈ pairs, B := Finset.sum_le_sum fun p hp =>
      hpair p.1 p.2 (ne_of_lt (Finset.mem_filter.mp hp).2)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hcard]

variable [Nonempty X]

theorem mean_fixed_uniform_noninjective_le (i : I) (a : X) :
    mean (fixedWeight (uniformWeight X) i a)
      (fun t => if Function.Injective t then (0 : ℝ) else 1) ≤
        ((Fintype.card I).choose 2 : ℝ) / (Fintype.card X : ℝ) := by
  let μ := fixedFactors (uniformWeight X) i a
  have hμ (j : I) : Palette.IsProbabilityWeight (μ j) := by
    dsimp only [μ, fixedFactors]
    split_ifs
    · exact isProbabilityWeight_pointWeight a
    · exact isProbabilityWeight_uniformWeight
  rw [fixedWeight_eq_piWeight]
  rw [div_eq_mul_inv]
  apply mean_noninjective_le_of_pair_bounds (isProbabilityWeight_pi hμ).1
  intro j l hjl
  by_cases hli : l = i
  · subst l
    have hji : j ≠ i := hjl
    have h := mean_pair_collision_le μ hμ i j hji
      (fun x => show μ j x ≤ (Fintype.card X : ℝ)⁻¹ by
        simp only [μ, fixedFactors, hji, ite_false, uniformWeight, one_div, le_refl])
    simpa only [eq_comm] using h
  · exact mean_pair_collision_le μ hμ j l (Ne.symm hjl)
      (fun x => by simp only [μ, fixedFactors, hli, ite_false, uniformWeight,
        one_div, le_refl])

end SingletonTransfer.WeightedKernel
