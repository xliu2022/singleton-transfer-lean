module

public import SingletonTransfer.Palette.FiniteIndependentCoverMass
public import SingletonTransfer.Theorems.CoordinateBudget
public import SingletonTransfer.Weighted.CoordinateSlices

/-!
# Coordinate concentration from dense shadow covers

The collision estimate supplies the square-root mass budget for unions of
independent shadow sets. This is the coordinate selector for arbitrary
positive factor weights; stationarity or optimality is not required.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Palette

open scoped BigOperators
open WeightedKernel

universe u v w
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
  {X : ι → Type v} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
  {Z : Type w}

theorem exists_coordinate_of_independent_shadow_covers
    (P : ∀ i, Palette 3 (X i)) {μ : ∀ i, X i → ℝ}
    (hμ : ∀ i, IsProbabilityWeight (μ i)) {q κ : ℝ} (hq : 2 ≤ q)
    (hd : ∀ i, 1 - 3 / q + 3 / q ^ 2 < (P i).weightedValue (μ i))
    (hshadow : ∀ i x, mass (μ i) ((P i).shadowNonneighbors x) ≤ 3 / (2 * q))
    (J : ι → Finset Z) (S : ∀ i, Z → Finset (X i))
    (hS : ∀ i z, z ∈ J i → ∀ x ∈ S i z, ∀ y ∈ S i z, ¬ (P i).Cooccurs x y)
    (hcount : (∑ i, ((J i).card : ℝ)) ≤ q)
    (hcoverage : 1 - κ ≤ mass (piWeight μ)
      (coordinateSliceUnion fun i => (J i).biUnion (S i)))
    (hκ : κ < (2 : ℝ) ^ (-18 : ℝ)) :
    ∃ j, (1 - 4 * κ) * q ≤ ((J j).card : ℝ) := by
  have hqpos : 0 < q := lt_of_lt_of_le (by norm_num) hq
  have hb : 0 ≤ 3 / (2 * q) := by positivity
  have hcoef : 0 < 3 - 2 * (3 / (2 * q)) := by
    have hu : 3 / (2 * q) ≤ 3 / 4 := by
      apply (div_le_iff₀ (by positivity : 0 < 2 * q)).mpr
      linarith only [hq]
    linarith only [hu]
  have hbudget : 1 - (1 - 3 / q + 3 / q ^ 2) =
      (3 - 2 * (3 / (2 * q))) * (1 / q) := by
    field_simp
    ring
  have hmass (i : ι) :
      mass (μ i) ((J i).biUnion (S i)) ≤ (3 / 2 : ℝ) * ((J i).card : ℝ) / q ∧
      mass (μ i) ((J i).biUnion (S i)) ^ 2 ≤ ((J i).card : ℝ) / q := by
    have h := independent_finset_cover_mass_bounds (P i) (J i) (S i) (hμ i)
      (hS i) (fun z hz => independent_set_mass_le_shadow (P i) (hμ i) hb
        (hshadow i) (S i z) (hS i z hz)) (hd i) hcoef hbudget.le
    constructor
    · exact h.1.trans_eq (by ring)
    · exact h.2.trans_eq (by ring)
  have hnormalized : (∑ i, ((J i).card : ℝ) / q) ≤ 1 := by
    rw [← Finset.sum_div]
    exact (div_le_one hqpos).mpr hcount
  obtain ⟨j, hj⟩ := CoordinateBudget.exists_heavy_coordinate
    (b := (3 / 2 : ℝ)) (x := fun i => ((J i).card : ℝ) / q)
    (s := fun i => mass (μ i) ((J i).biUnion (S i)))
    (by norm_num) (fun i => by positivity) hnormalized
    (fun i => mass_nonneg (hμ i).1 _)
    (fun i => by simpa only [mul_div_assoc] using (hmass i).1)
    (fun i => Real.le_sqrt_of_sq_le (hmass i).2)
    ((coordinateSliceUnion_mass_ge_iff hμ _).mp hcoverage)
    (by simpa only [show (-8 * (3 / 2 : ℝ) ^ 2) = -18 by norm_num] using hκ)
  exact ⟨j, (le_div_iff₀ hqpos).mp hj⟩

end SingletonTransfer.Palette
