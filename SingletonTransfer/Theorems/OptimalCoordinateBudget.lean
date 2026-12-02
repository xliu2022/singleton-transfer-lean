module

public import SingletonTransfer.Theorems.CoordinateBudget
public import SingletonTransfer.Theorems.OptimalMomentSubsets
public import SingletonTransfer.Weighted.CoordinateSlices
public import Mathlib.Algebra.BigOperators.Field

/-!
# Coordinate budgets for optimal palette weights

The optimal-weight moment bounds supply both section-mass bounds in the
coordinate budget lemma. The integer `n i` counts assigned roots and may
exceed the number of distinct selected colors, as in the product selector.
-/

@[expose] public section

namespace SingletonTransfer.Palette

open scoped BigOperators

universe u v
variable {ι : Type u} [Fintype ι] {V : ι → Type v} [∀ i, Fintype (V i)] {k : ℕ}

/-- The coordinate concentration conclusion with the moment estimates supplied
by actual optimal palette weights. Different coordinates may have different
finite color types. -/
theorem exists_coordinate_with_large_optimal_budget
    (P : ∀ i, Palette k (V i)) (hP : ∀ i, (P i).Rainbow) (hk : 3 ≤ k)
    {q κ : ℝ} (hqc : 2 * (k.choose 2 : ℝ) ≤ q)
    (hqA : 2 * MomentBounds.correction k ≤ q)
    {μ : ∀ i, V i → ℝ} (hμ : ∀ i, IsProbabilityWeight (μ i))
    (hopt : ∀ i, weightedValue (P i) (μ i) = lagrangian (P i))
    (hdensity : ∀ i, MomentBounds.threshold k q < lagrangian (P i))
    (S : ∀ i, Finset (V i)) {n : ι → ℕ} (hS : ∀ i, (S i).card ≤ n i)
    (hbudget : (∑ i, (n i : ℝ)) ≤ q)
    (hprod : (∏ i, (1 - ∑ a ∈ S i, μ i a)) ≤ κ)
    (hκ : κ < (2 : ℝ) ^ (-8 * (k : ℝ) ^ 2)) :
    ∃ j, (1 - 4 * κ) * q ≤ (n j : ℝ) := by
  classical
  have hqpos := MomentBounds.q_pos_of_pair_bound (by omega : 2 ≤ k) hqc
  have hnormalized : (∑ i, (n i : ℝ) / q) ≤ 1 := by
    rw [← Finset.sum_div]
    exact (div_le_one hqpos).mpr hbudget
  have hs : ∀ i, (∑ a ∈ S i, μ i a) ≤
      min ((k : ℝ) * ((n i : ℝ) / q)) (Real.sqrt ((n i : ℝ) / q)) := by
    intro i
    simpa only [mul_div_assoc] using
      optimal_subset_weight_le_min (P i) (hP i) hk hqc hqA
        (hμ i) (hopt i) (hdensity i) (S i) (hS i)
  obtain ⟨j, hj⟩ := CoordinateBudget.exists_heavy_coordinate_of_min
    (b := (k : ℝ)) (x := fun i => (n i : ℝ) / q)
    (s := fun i => ∑ a ∈ S i, μ i a)
    (by exact_mod_cast (by omega : 1 ≤ k))
    (fun i => div_nonneg (Nat.cast_nonneg (n i)) hqpos.le) hnormalized
    (fun i => Finset.sum_nonneg fun a _ => (hμ i).1 a) hs hprod hκ
  exact ⟨j, (le_div_iff₀ hqpos).mp hj⟩

/-- Natural root budget, with the literal integer parameter inequalities. -/
theorem exists_coordinate_with_large_optimal_budget_nat
    (P : ∀ i, Palette k (V i)) (hP : ∀ i, (P i).Rainbow) (hk : 3 ≤ k)
    {q : ℕ} {κ : ℝ} (hqc : 2 * k.choose 2 ≤ q)
    (hqA : 2 * (3 * k * (k.choose 3 + k.choose 4) + 1) ≤ q)
    {μ : ∀ i, V i → ℝ} (hμ : ∀ i, IsProbabilityWeight (μ i))
    (hopt : ∀ i, weightedValue (P i) (μ i) = lagrangian (P i))
    (hdensity : ∀ i, MomentBounds.threshold k (q : ℝ) < lagrangian (P i))
    (S : ∀ i, Finset (V i)) {n : ι → ℕ} (hS : ∀ i, (S i).card ≤ n i)
    (hbudget : ∑ i, n i ≤ q)
    (hprod : (∏ i, (1 - ∑ a ∈ S i, μ i a)) ≤ κ)
    (hκ : κ < (2 : ℝ) ^ (-8 * (k : ℝ) ^ 2)) :
    ∃ j, (1 - 4 * κ) * (q : ℝ) ≤ (n j : ℝ) := by
  apply exists_coordinate_with_large_optimal_budget P hP hk
    (by exact_mod_cast hqc) ?_ hμ hopt hdensity S hS ?_ hprod hκ
  · unfold MomentBounds.correction
    exact_mod_cast hqA
  · exact_mod_cast hbudget

/-- Actual coordinate slices covering mass at least `1 - κ` force the same
concentration of assigned roots. -/
theorem exists_coordinate_with_large_optimal_budget_of_slice_coverage [DecidableEq ι]
    (P : ∀ i, Palette k (V i)) (hP : ∀ i, (P i).Rainbow) (hk : 3 ≤ k)
    {q κ : ℝ} (hqc : 2 * (k.choose 2 : ℝ) ≤ q)
    (hqA : 2 * MomentBounds.correction k ≤ q)
    {μ : ∀ i, V i → ℝ} (hμ : ∀ i, IsProbabilityWeight (μ i))
    (hopt : ∀ i, weightedValue (P i) (μ i) = lagrangian (P i))
    (hdensity : ∀ i, MomentBounds.threshold k q < lagrangian (P i))
    (S : ∀ i, Finset (V i)) {n : ι → ℕ} (hS : ∀ i, (S i).card ≤ n i)
    (hbudget : (∑ i, (n i : ℝ)) ≤ q)
    (hcoverage : 1 - κ ≤ WeightedKernel.mass (WeightedKernel.piWeight μ)
      (WeightedKernel.coordinateSliceUnion S))
    (hκ : κ < (2 : ℝ) ^ (-8 * (k : ℝ) ^ 2)) :
    ∃ j, (1 - 4 * κ) * q ≤ (n j : ℝ) := by
  apply exists_coordinate_with_large_optimal_budget P hP hk hqc hqA
    hμ hopt hdensity S hS hbudget ?_ hκ
  simpa only [WeightedKernel.mass] using
    (WeightedKernel.coordinateSliceUnion_mass_ge_iff hμ S).mp hcoverage

/-- Natural assigned-root budget and the actual coverage hypothesis. -/
theorem exists_coordinate_with_large_optimal_budget_of_slice_coverage_nat [DecidableEq ι]
    (P : ∀ i, Palette k (V i)) (hP : ∀ i, (P i).Rainbow) (hk : 3 ≤ k)
    {q : ℕ} {κ : ℝ} (hqc : 2 * k.choose 2 ≤ q)
    (hqA : 2 * (3 * k * (k.choose 3 + k.choose 4) + 1) ≤ q)
    {μ : ∀ i, V i → ℝ} (hμ : ∀ i, IsProbabilityWeight (μ i))
    (hopt : ∀ i, weightedValue (P i) (μ i) = lagrangian (P i))
    (hdensity : ∀ i, MomentBounds.threshold k (q : ℝ) < lagrangian (P i))
    (S : ∀ i, Finset (V i)) {n : ι → ℕ} (hS : ∀ i, (S i).card ≤ n i)
    (hbudget : ∑ i, n i ≤ q)
    (hcoverage : 1 - κ ≤ WeightedKernel.mass (WeightedKernel.piWeight μ)
      (WeightedKernel.coordinateSliceUnion S))
    (hκ : κ < (2 : ℝ) ^ (-8 * (k : ℝ) ^ 2)) :
    ∃ j, (1 - 4 * κ) * (q : ℝ) ≤ (n j : ℝ) := by
  apply exists_coordinate_with_large_optimal_budget_nat P hP hk hqc hqA
    hμ hopt hdensity S hS hbudget ?_ hκ
  simpa only [WeightedKernel.mass] using
    (WeightedKernel.coordinateSliceUnion_mass_ge_iff hμ S).mp hcoverage

end SingletonTransfer.Palette
