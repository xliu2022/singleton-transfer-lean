module

public import SingletonTransfer.Weighted.PiKernel
public import SingletonTransfer.Weighted.IndependentSets

/-!
# Independent sets in actual finite products of weighted kernels

The product weights and kernel entries are the finite products defined in
`PiKernel`. The operator estimate is supplied by the proved tensor theorem.
-/

@[expose] public section

namespace SingletonTransfer.WeightedKernel

open scoped BigOperators

universe u v
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
variable {X : ι → Type v} [∀ i, Fintype (X i)]

/-- The squared covariance bound for a finite dependent product of kernels. -/
theorem cross_mass_sq_le_pi {μ : ∀ i, X i → ℝ}
    {K : ∀ i, X i → X i → ℝ} {ρ : ℝ}
    (hμ : ∀ i, Palette.IsProbabilityWeight (μ i))
    (hK : ∀ i, DoublyStochastic (μ i) (K i))
    (hKpos : ∀ i x y, 0 ≤ K i x y)
    (hρ : ∀ i, MeanZeroBound (μ i) (K i) ρ)
    (A B : Finset (∀ i, X i))
    (hcross : ∀ x ∈ A, ∀ y ∈ B, piKernel K x y = 0) :
    (mass (piWeight μ) A * mass (piWeight μ) B) ^ 2 ≤
      ρ ^ 2 * (mass (piWeight μ) A * (1 - mass (piWeight μ) A)) *
        (mass (piWeight μ) B * (1 - mass (piWeight μ) B)) := by
  exact cross_mass_sq_le (isProbabilityWeight_pi hμ) (DoublyStochastic.pi hK)
    (meanZeroBound_pi hμ hK hKpos hρ) A B hcross

/-- Cross-independent sets in any finite dependent product satisfy the same bound. -/
theorem cross_mass_le_pi {μ : ∀ i, X i → ℝ}
    {K : ∀ i, X i → X i → ℝ} {ρ : ℝ}
    (hμ : ∀ i, Palette.IsProbabilityWeight (μ i))
    (hK : ∀ i, DoublyStochastic (μ i) (K i))
    (hKpos : ∀ i x y, 0 ≤ K i x y)
    (hρ : ∀ i, MeanZeroBound (μ i) (K i) ρ)
    (A B : Finset (∀ i, X i))
    (hcross : ∀ x ∈ A, ∀ y ∈ B, piKernel K x y = 0)
    (ha : 0 < mass (piWeight μ) A) :
    mass (piWeight μ) B ≤ ρ ^ 2 / mass (piWeight μ) A := by
  exact cross_mass_le (isProbabilityWeight_pi hμ) (DoublyStochastic.pi hK)
    (meanZeroBound_pi hμ hK hKpos hρ) A B hcross ha

/-- The sharp independent-set bound is uniform in the number of factors. -/
theorem independent_mass_le_pi {μ : ∀ i, X i → ℝ}
    {K : ∀ i, X i → X i → ℝ} {ρ : ℝ}
    (hμ : ∀ i, Palette.IsProbabilityWeight (μ i))
    (hK : ∀ i, DoublyStochastic (μ i) (K i))
    (hKpos : ∀ i x y, 0 ≤ K i x y)
    (hρ : ∀ i, MeanZeroBound (μ i) (K i) ρ) (hρ0 : 0 ≤ ρ)
    (A : Finset (∀ i, X i))
    (hind : ∀ x ∈ A, ∀ y ∈ A, piKernel K x y = 0) :
    mass (piWeight μ) A ≤ ρ / (1 + ρ) := by
  exact independent_mass_le (isProbabilityWeight_pi hμ) (DoublyStochastic.pi hK)
    (meanZeroBound_pi hμ hK hKpos hρ) hρ0 A hind

end SingletonTransfer.WeightedKernel
