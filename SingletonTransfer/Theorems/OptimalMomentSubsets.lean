module

public import SingletonTransfer.Theorems.OptimalMoments
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Real.Sqrt

/-!
# Mass bounds for small sets of optimal colors

The maximum-weight and second-moment conclusions give the two bounds used
in the later coordinate budget argument. Finite Cauchy--Schwarz applies
directly to each selected set, including the empty set.
-/

@[expose] public section

namespace SingletonTransfer.Palette

open scoped BigOperators

universe v
variable {k : ℕ} {V : Type v} [Fintype V]

theorem optimal_subset_weight_bounds (P : Palette k V) (hP : P.Rainbow)
    (hk : 3 ≤ k) {q : ℝ} (hqc : 2 * (k.choose 2 : ℝ) ≤ q)
    (hqA : 2 * MomentBounds.correction k ≤ q) {μ : V → ℝ}
    (hμ : IsProbabilityWeight μ) (hopt : weightedValue P μ = lagrangian P)
    (hdensity : MomentBounds.threshold k q < lagrangian P)
    (S : Finset V) {n : ℕ} (hS : S.card ≤ n) :
    (∑ x ∈ S, μ x) ≤ (k : ℝ) * (n : ℝ) / q ∧
      (∑ x ∈ S, μ x) ^ 2 ≤ (n : ℝ) / q := by
  obtain ⟨hmax, hmoment⟩ := optimal_weight_moment_bounds P hP hk hqc hqA hμ hopt hdensity
  have hqpos := MomentBounds.q_pos_of_pair_bound (by omega : 2 ≤ k) hqc
  have hcard : (S.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hS
  constructor
  · calc
      (∑ x ∈ S, μ x) ≤ ∑ _x ∈ S, (k : ℝ) / q :=
        Finset.sum_le_sum fun x _ => (hmax x).le
      _ = (S.card : ℝ) * ((k : ℝ) / q) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) * ((k : ℝ) / q) :=
        mul_le_mul_of_nonneg_right hcard (div_nonneg (Nat.cast_nonneg k) hqpos.le)
      _ = (k : ℝ) * (n : ℝ) / q := by ring
  · have hcs : (∑ x ∈ S, μ x) ^ 2 ≤ (S.card : ℝ) * ∑ x ∈ S, μ x ^ 2 := by
      simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] using
        Finset.sum_mul_sq_le_sq_mul_sq S (fun _x : V => (1 : ℝ)) μ
    have hsub : (∑ x ∈ S, μ x ^ 2) ≤ ∑ x, μ x ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
        (fun x _ _ => sq_nonneg (μ x))
    calc
      (∑ x ∈ S, μ x) ^ 2 ≤ (S.card : ℝ) * ∑ x ∈ S, μ x ^ 2 := hcs
      _ ≤ (S.card : ℝ) * (1 / q) :=
        mul_le_mul_of_nonneg_left (hsub.trans hmoment.le) (Nat.cast_nonneg S.card)
      _ ≤ (n : ℝ) * (1 / q) :=
        mul_le_mul_of_nonneg_right hcard (one_div_nonneg.mpr hqpos.le)
      _ = (n : ℝ) / q := by ring

/-- The mass bound in precisely the minimum form used by the budget lemma. -/
theorem optimal_subset_weight_le_min (P : Palette k V) (hP : P.Rainbow)
    (hk : 3 ≤ k) {q : ℝ} (hqc : 2 * (k.choose 2 : ℝ) ≤ q)
    (hqA : 2 * MomentBounds.correction k ≤ q) {μ : V → ℝ}
    (hμ : IsProbabilityWeight μ) (hopt : weightedValue P μ = lagrangian P)
    (hdensity : MomentBounds.threshold k q < lagrangian P)
    (S : Finset V) {n : ℕ} (hS : S.card ≤ n) :
    (∑ x ∈ S, μ x) ≤ min ((k : ℝ) * (n : ℝ) / q) (Real.sqrt ((n : ℝ) / q)) := by
  obtain ⟨hlinear, hsquare⟩ := optimal_subset_weight_bounds P hP hk hqc hqA hμ hopt hdensity S hS
  exact le_min hlinear (Real.le_sqrt_of_sq_le hsquare)

end SingletonTransfer.Palette
