module

public import SingletonTransfer.Regularity.RationalReducedCountingParameters
public import SingletonTransfer.Regularity.FixedBoundaryCopyBudget

/-! Executable rational versions of the original-host copy coefficients. -/

@[expose] public section

namespace SingletonTransfer.Regularity.ComplexPartition

open PartiteComplex

universe u
variable {J : Type u} [Fintype J] {k : ℕ}

/-- Positive copy coefficient after the alphabet is bounded by `U`. -/
def rationalBoundedCopyCoefficient (F : KGraph k J) (U : ℕ) (τ : ℚ) : ℚ :=
  (1/4 : ℚ)*τ^F.edges.card*((U : ℚ)⁻¹)^(rationalCountingFaces (J := J) (k-1)).card

/-- The retained-order normalization, still a rational number. -/
def rationalOriginalHostCopyCoefficient (F : KGraph k J) (U : ℕ) (τ : ℚ) : ℚ :=
  rationalBoundedCopyCoefficient F U τ / (2*(U : ℚ))^Fintype.card J

theorem rationalBoundedCopyCoefficient_pos (F : KGraph k J) {U : ℕ} (hU : 0 < U)
    {τ : ℚ} (hτ : 0 < τ) : 0 < rationalBoundedCopyCoefficient F U τ := by
  unfold rationalBoundedCopyCoefficient
  positivity

theorem rationalOriginalHostCopyCoefficient_pos (F : KGraph k J) {U : ℕ} (hU : 0 < U)
    {τ : ℚ} (hτ : 0 < τ) : 0 < rationalOriginalHostCopyCoefficient F U τ := by
  exact div_pos (rationalBoundedCopyCoefficient_pos F hU hτ) (by positivity)

theorem rationalBoundedCopyCoefficient_cast (F : KGraph k J) (U : ℕ) (τ : ℚ) :
    (rationalBoundedCopyCoefficient F U τ : ℝ) = boundedFixedBoundaryCoefficient F U (τ : ℝ) := by
  simp only [rationalBoundedCopyCoefficient, boundedFixedBoundaryCoefficient,
    rationalCountingFaces_eq, Rat.cast_mul, Rat.cast_div, Rat.cast_one,
    Rat.cast_ofNat, Rat.cast_pow, Rat.cast_inv, Rat.cast_natCast]

theorem rationalOriginalHostCopyCoefficient_cast (F : KGraph k J) (U : ℕ) (τ : ℚ) :
    (rationalOriginalHostCopyCoefficient F U τ : ℝ) = originalHostCopyCoefficient F U (τ : ℝ) := by
  simp only [rationalOriginalHostCopyCoefficient, originalHostCopyCoefficient,
    rationalBoundedCopyCoefficient_cast, Rat.cast_div, Rat.cast_pow, Rat.cast_mul,
    Rat.cast_ofNat, Rat.cast_natCast]

end SingletonTransfer.Regularity.ComplexPartition
