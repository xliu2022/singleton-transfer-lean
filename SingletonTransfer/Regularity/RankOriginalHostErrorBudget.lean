module

public import SingletonTransfer.Regularity.TopFacePartitionVolumes
public import SingletonTransfer.Regularity.RankHostGeometry

/-!
# A numerical original-host error after the hierarchy complexity bound

Every active alphabet is bounded by the actual complexity. This gives a
finite numerical upper bound on the local profile denominator. After that
bound is known, a single positive host test error is small relative to all
actual fixed-boundary cells, uniformly over the returned alphabet vector.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open scoped BigOperators

attribute [local instance] Classical.propDecidable

/-- The maximum local profile count supplied by one alphabet bound. -/
def localProfileCountBound (r U : ℕ) : ℕ :=
  U ^ (∑ j ∈ Finset.Icc 1 (r + 1), (r + 2).choose j)

theorem localProfileCountBound_pos (r : ℕ) {U : ℕ} (hU : 0 < U) :
    0 < localProfileCountBound r U := pow_pos hU _

/-- The entire active alphabet vector has a uniform local profile bound. -/
theorem local_profile_count_le_bound (r U : ℕ) (a : ℕ → ℕ)
    (ha : ∀ j ∈ Finset.Icc 1 (r + 1), a j ≤ U) :
    (∏ j ∈ Finset.Icc 1 (r + 1), a j ^ (r + 2).choose j) ≤
      localProfileCountBound r U := by
  calc
    _ ≤ ∏ j ∈ Finset.Icc 1 (r + 1), U ^ (r + 2).choose j :=
      Finset.prod_le_prod fun j hj => Nat.pow_le_pow_left (ha j hj) _
    _ = _ := by rw [Finset.prod_pow_eq_pow_sum]; rfl

/-- A positive error depending only on the already chosen complexity. -/
def rankOriginalHostError (r U : ℕ) (κ : ℝ) : ℝ :=
  κ / ((2 * (U : ℝ)) ^ (r + 2) * localProfileCountBound r U)

theorem rankOriginalHostError_pos (r : ℕ) {U : ℕ} (hU : 0 < U)
    {κ : ℝ} (hκ : 0 < κ) : 0 < rankOriginalHostError r U κ := by
  have hcount : (0 : ℝ) < localProfileCountBound r U :=
    Nat.cast_pos.mpr (localProfileCountBound_pos r hU)
  have hU' : (0 : ℝ) < U := Nat.cast_pos.mpr hU
  unfold rankOriginalHostError
  positivity

/-- Retention and the complexity bound normalize the original host's
absolute test error to the actual common full-profile cell volume. -/
theorem rankOriginalHostError_mul_pow_le
    (r U n N : ℕ) (a : ℕ → ℕ) (hU : 0 < U) (hn : 0 < n)
    (ha : ∀ j ∈ Finset.Icc 1 (r + 1), 0 < a j)
    (haU : ∀ j ∈ Finset.Icc 1 (r + 1), a j ≤ U)
    {κ : ℝ} (hκ : 0 ≤ κ)
    (hretained : (N : ℝ) ≤ 2 * U * n) :
    rankOriginalHostError r U κ * (N : ℝ) ^ (r + 2) ≤
      κ * topCellVolume r a n := by
  let L : ℕ := ∏ j ∈ Finset.Icc 1 (r + 1), a j ^ (r + 2).choose j
  have hL : 0 < L := Finset.prod_pos fun j hj => pow_pos (ha j hj) _
  have hLbound : L ≤ localProfileCountBound r U := local_profile_count_le_bound r U a haU
  have hB : (0 : ℝ) < localProfileCountBound r U :=
    Nat.cast_pos.mpr (localProfileCountBound_pos r hU)
  have hUpow : (0 : ℝ) < (2 * (U : ℝ)) ^ (r + 2) := by positivity
  have herror : 0 ≤ rankOriginalHostError r U κ :=
    div_nonneg hκ (mul_pos hUpow hB).le
  have hpow := pow_le_pow_left₀ (Nat.cast_nonneg N) hretained (r + 2)
  have hfirst : rankOriginalHostError r U κ * (N : ℝ) ^ (r + 2) ≤
      κ * ((n : ℝ) ^ (r + 2) / localProfileCountBound r U) := by
    calc
      _ ≤ rankOriginalHostError r U κ * (2 * U * n) ^ (r + 2) :=
        mul_le_mul_of_nonneg_left hpow herror
      _ = _ := by
        rw [mul_pow]
        unfold rankOriginalHostError
        field_simp
  have hdiv : (n : ℝ) ^ (r + 2) / localProfileCountBound r U ≤
      (n : ℝ) ^ (r + 2) / L :=
    div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr hL) (Nat.cast_le.mpr hLbound)
  exact hfirst.trans (mul_le_mul_of_nonneg_left hdiv hκ)

end ComplexPartition

namespace RankHostGeometry

open VertexRefinement

universe u v

/-- The actual half-retention invariant and actual complexity bound give
the original-host to final-class-order ratio used by density extraction. -/
theorem host_card_le_twice_complexity_order
    {r : ℕ} {Host : Type v} [Fintype Host]
    (S : RankHostGeometry.{u, v} r Host) {U : ℕ}
    (hcomplex : S.complexity ≤ U) (hdiscard : S.DiscardBudget (1 / 2)) :
    (Fintype.card Host : ℝ) ≤ 2 * U * S.order := by
  have hretained := S.retained_card_ge hdiscard
  rw [S.total_card, Nat.cast_mul] at hretained
  have hindex : (Fintype.card S.Index : ℝ) ≤ U :=
    Nat.cast_le.mpr (S.index_card_le_complexity.trans hcomplex)
  have hmul := mul_le_mul_of_nonneg_right hindex (Nat.cast_nonneg S.order)
  linarith only [hretained, hmul]

end RankHostGeometry

end SingletonTransfer.Regularity
