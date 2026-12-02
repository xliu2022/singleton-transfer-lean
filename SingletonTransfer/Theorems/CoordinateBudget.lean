module

public import SingletonTransfer.Weighted.CoordinateBudgetBasic
public import SingletonTransfer.Weighted.CoordinateBudgetLog

/-!
# Concentration of a coordinate budget

The manuscript's `fu-lem:budget`, for an arbitrary finite index type and real
`b ≥ 1`. The threshold uses real exponentiation. The original weak bounds on
the section masses include zero masses and masses equal to one.
-/

@[expose] public section

namespace SingletonTransfer.CoordinateBudget

open scoped BigOperators

universe u
variable {ι : Type u} [Fintype ι]

/-- A sufficiently small complementary product forces almost all budget onto
one actual coordinate. -/
theorem exists_heavy_coordinate {b κ : ℝ} {x s : ι → ℝ}
    (hb : 1 ≤ b) (hx0 : ∀ i, 0 ≤ x i) (hsum : ∑ i, x i ≤ 1)
    (hs0 : ∀ i, 0 ≤ s i) (hslinear : ∀ i, s i ≤ b * x i)
    (hssqrt : ∀ i, s i ≤ Real.sqrt (x i))
    (hprod : ∏ i, (1 - s i) ≤ κ)
    (hκ : κ < (2 : ℝ) ^ (-8 * b ^ 2)) :
    ∃ j, 1 - 4 * κ ≤ x j := by
  classical
  have hex : ∃ j, 1 - 1 / (2 * b) < x j := by
    by_contra h
    have hall : ∀ i, x i ≤ 1 - 1 / (2 * b) := by
      intro i
      exact le_of_not_gt (fun hi => h ⟨i, hi⟩)
    have hlow := product_lower_bound_of_no_heavy_coordinate
      hb hx0 hsum hs0 hslinear hssqrt hall
    exact (not_lt_of_ge (hlow.trans hprod)) hκ
  obtain ⟨j, hj⟩ := hex
  have hlow := heavy_coordinate_product_lower hb hx0 hsum hs0 hslinear hssqrt j hj
  exact ⟨j, by linarith⟩

/-- The literal minimum-form hypothesis from the manuscript. -/
theorem exists_heavy_coordinate_of_min {b κ : ℝ} {x s : ι → ℝ}
    (hb : 1 ≤ b) (hx0 : ∀ i, 0 ≤ x i) (hsum : ∑ i, x i ≤ 1)
    (hs0 : ∀ i, 0 ≤ s i)
    (hs : ∀ i, s i ≤ min (b * x i) (Real.sqrt (x i)))
    (hprod : ∏ i, (1 - s i) ≤ κ)
    (hκ : κ < (2 : ℝ) ^ (-8 * b ^ 2)) :
    ∃ j, 1 - 4 * κ ≤ x j :=
  exists_heavy_coordinate hb hx0 hsum hs0
    (fun i => (le_min_iff.mp (hs i)).1)
    (fun i => (le_min_iff.mp (hs i)).2) hprod hκ

end SingletonTransfer.CoordinateBudget
