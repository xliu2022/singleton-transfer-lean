module

public import SingletonTransfer.Regularity.FixedBoundaryReducedCounting

/-!
# A positive original-host copy bound before the final alphabet is known

A uniform upper bound on every hierarchy alphabet gives a uniform lower
bound for the strong-counting coefficient. Actual half retention then
converts class-order normalization into original-host normalization.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open scoped BigOperators
open PartiteComplex

universe u

variable {J : Type u} [Fintype J] {k : ℕ}

/-- A coefficient depending only on the target, complexity and top density. -/
def boundedFixedBoundaryCoefficient (F : KGraph k J) (U : ℕ) (τ : ℝ) : ℝ :=
  (1 / 4 : ℝ) * τ ^ F.edges.card *
    ((U : ℝ)⁻¹) ^ (completeFaces (I := J) (k - 1)).card

/-- The bounded-complexity coefficient is strictly positive. -/
theorem boundedFixedBoundaryCoefficient_pos (F : KGraph k J)
    {U : ℕ} (hU : 0 < U) {τ : ℝ} (hτ : 0 < τ) :
    0 < boundedFixedBoundaryCoefficient F U τ := by
  unfold boundedFixedBoundaryCoefficient
  exact mul_pos (mul_pos (by norm_num) (pow_pos hτ _))
    (pow_pos (inv_pos.mpr (Nat.cast_pos.mpr hU)) _)

/-- Every positive alphabet bounded by U gives at least this same coefficient. -/
theorem boundedFixedBoundaryCoefficient_le (F : KGraph k J)
    (a : ℕ → ℕ) {U : ℕ}
    (ha : ∀ j, 0 < a j) (haU : ∀ j, a j ≤ U)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    boundedFixedBoundaryCoefficient F U τ ≤ fixedBoundaryCopyCoefficient F a τ := by
  unfold boundedFixedBoundaryCoefficient fixedBoundaryCopyCoefficient
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) (pow_nonneg hτ _))
  rw [← Finset.prod_const]
  apply Finset.prod_le_prod₀
  · intro Y _
    exact inv_nonneg.mpr (Nat.cast_nonneg _)
  · intro Y _
    exact inv_anti₀ (Nat.cast_pos.mpr (ha Y.card)) (Nat.cast_le.mpr (haU Y.card))

/-- A fixed positive copy proportion measured against the original host. -/
def originalHostCopyCoefficient (F : KGraph k J) (U : ℕ) (τ : ℝ) : ℝ :=
  boundedFixedBoundaryCoefficient F U τ / (2 * (U : ℝ)) ^ Fintype.card J

theorem originalHostCopyCoefficient_pos (F : KGraph k J)
    {U : ℕ} (hU : 0 < U) {τ : ℝ} (hτ : 0 < τ) :
    0 < originalHostCopyCoefficient F U τ := by
  unfold originalHostCopyCoefficient
  exact div_pos (boundedFixedBoundaryCoefficient_pos F hU hτ)
    (pow_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr hU)) _)

/-- Actual retained volume pays the entire change of normalization. -/
theorem originalHostCopyCoefficient_mul_pow_le
    (F : KGraph k J) (a : ℕ → ℕ) {U n N : ℕ}
    (hU : 0 < U) (ha : ∀ j, 0 < a j) (haU : ∀ j, a j ≤ U)
    {τ : ℝ} (hτ : 0 < τ) (hretained : (N : ℝ) ≤ 2 * U * n) :
    originalHostCopyCoefficient F U τ * (N : ℝ) ^ Fintype.card J ≤
      fixedBoundaryCopyCoefficient F a τ * (n : ℝ) ^ Fintype.card J := by
  have hpow := pow_le_pow_left₀ (Nat.cast_nonneg N) hretained (Fintype.card J)
  have hcoef := boundedFixedBoundaryCoefficient_le F a ha haU hτ.le
  calc
    _ ≤ originalHostCopyCoefficient F U τ * (2 * (U : ℝ) * n) ^ Fintype.card J :=
      mul_le_mul_of_nonneg_left hpow (originalHostCopyCoefficient_pos F hU hτ).le
    _ = boundedFixedBoundaryCoefficient F U τ * (n : ℝ) ^ Fintype.card J := by
      unfold originalHostCopyCoefficient
      rw [mul_pow]
      have hden : (2 * (U : ℝ)) ^ Fintype.card J ≠ 0 :=
        ne_of_gt (pow_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr hU)) _)
      field_simp
      simp only [mul_pow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hcoef (pow_nonneg (Nat.cast_nonneg _) _)

end SingletonTransfer.Regularity.ComplexPartition
