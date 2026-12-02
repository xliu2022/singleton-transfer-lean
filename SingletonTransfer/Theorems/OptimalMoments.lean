module

public import SingletonTransfer.Palette.MaxOptimalWeight
public import SingletonTransfer.Palette.CollisionMoments

/-!
# Optimal-weight moment bounds

This is the manuscript's moment lemma. Of its global parameter conditions,
only q >= 2c and q >= 2A are needed here. The proof uses the actual rainbow
palette, its optimal weighting, and the proved finite collision estimate.
-/

@[expose] public section

namespace SingletonTransfer.Palette

open scoped BigOperators

universe v
variable {k : ℕ} {V : Type v} [Fintype V]

theorem optimal_weight_moment_bounds (P : Palette k V) (hP : P.Rainbow)
    (hk : 3 ≤ k) {q : ℝ} (hqc : 2 * (k.choose 2 : ℝ) ≤ q)
    (hqA : 2 * MomentBounds.correction k ≤ q) {μ : V → ℝ}
    (hμ : IsProbabilityWeight μ) (hopt : weightedValue P μ = lagrangian P)
    (hdensity : MomentBounds.threshold k q < lagrangian P) :
    (∀ x, μ x < (k : ℝ) / q) ∧ (∑ x, μ x ^ 2) < 1 / q := by
  refine ⟨optimal_weight_lt_div P hP hk hqc hμ hopt hdensity, ?_⟩
  obtain ⟨hS₂max, hS₃max⟩ := optimal_power_sums_le P hP hk hqc hμ hopt hdensity
  have hcollision : lagrangian P ≤
      1 - (k.choose 2 : ℝ) * (∑ x, μ x ^ 2) +
        3 * (k.choose 3 : ℝ) * (∑ x, μ x ^ 3) +
        3 * (k.choose 4 : ℝ) * (∑ x, μ x ^ 2) ^ 2 := by
    rw [← hopt]
    exact weightedValue_le_collision_moments P hP hμ
  exact MomentBounds.second_moment_numeric hk hqA
    (Finset.sum_nonneg fun x _ => sq_nonneg (μ x)) hS₂max hS₃max hcollision hdensity

/-- Natural q, with the literal integer parameter inequalities from the paper. -/
theorem optimal_weight_moment_bounds_nat (P : Palette k V) (hP : P.Rainbow)
    (hk : 3 ≤ k) {q : ℕ} (hqc : 2 * k.choose 2 ≤ q)
    (hqA : 2 * (3 * k * (k.choose 3 + k.choose 4) + 1) ≤ q) {μ : V → ℝ}
    (hμ : IsProbabilityWeight μ) (hopt : weightedValue P μ = lagrangian P)
    (hdensity : MomentBounds.threshold k (q : ℝ) < lagrangian P) :
    (∀ x, μ x < (k : ℝ) / (q : ℝ)) ∧ (∑ x, μ x ^ 2) < 1 / (q : ℝ) := by
  apply optimal_weight_moment_bounds P hP hk (by exact_mod_cast hqc) ?_ hμ hopt hdensity
  unfold MomentBounds.correction
  exact_mod_cast hqA

end SingletonTransfer.Palette
