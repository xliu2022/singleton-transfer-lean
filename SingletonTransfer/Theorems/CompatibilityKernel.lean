module

public import SingletonTransfer.Palette.CompatibilityMass
public import SingletonTransfer.Palette.OptimalSupport
public import SingletonTransfer.Weighted.MixingKernel

/-!
# The compatibility kernel of an optimal palette weight

The conditional-degree estimate supplies the missing-row bound on the actual
positive support. Applying the dense-relation construction then produces a
symmetric supported kernel with the prescribed stationary measure and the
`3ε` mean-zero bound.
-/

@[expose] public section

namespace SingletonTransfer.Palette

open scoped BigOperators
open WeightedKernel

universe u v
variable {k : ℕ} {V : Type u} {U : Type v} [Fintype V]

/-- Optimality produces the compatibility kernel on the actual positive
support. Compatibility is taken in the ambient palette `E`, which may contain
additional colors used to complete prescribed pairs. -/
theorem exists_compatibilityKernel_on_support {P : Palette k V} {E : Palette k U}
    (f : Hom P E) {μ : V → ℝ} (hμ : IsProbabilityWeight μ)
    (hopt : weightedValue P μ = lagrangian P)
    {ε : ℝ} (hε : 0 < ε) (hε3 : ε ≤ 1 / 3)
    (hdeficit : (k : ℝ) * ((k - 1 : ℕ) : ℝ) * (1 - lagrangian P) ≤ ε) :
    ∃ K : weightSupport μ → weightSupport μ → ℝ,
      (∀ x y, 0 ≤ K x y) ∧
      Supported (fun x y => Compatible E (f x.val) (f y.val)) K ∧
      DoublyStochastic (fun x => μ x.val) K ∧
      MeanZeroBound (fun x => μ x.val) K (3 * ε) ∧
      ∀ x y, K x y = K y x := by
  classical
  have hpos (x : weightSupport μ) : 0 < μ x.val := mem_weightSupport.mp x.property
  have hsym : Std.Symm (fun x y : weightSupport μ =>
      Compatible E (f x.val) (f y.val)) := by
    constructor
    intro x y h s t hst
    obtain ⟨a, ha, ht, hs⟩ := h t s hst.symm
    exact ⟨a, ha, hs, ht⟩
  have hrow (x : weightSupport μ) :
      rowMass (fun y : weightSupport μ => μ y.val)
        (missing (fun y z => Compatible E (f y.val) (f z.val))) x ≤ ε := by
    calc
      _ = ∑ y ∈ weightSupport μ,
          if Compatible E (f x.val) (f y) then 0 else μ y := by
        simp only [rowMass, missing, mul_ite, mul_zero, mul_one]
        exact Finset.sum_coe_sort (weightSupport μ)
          (fun y => if Compatible E (f x.val) (f y) then 0 else μ y)
      _ ≤ ∑ y, if Compatible E (f x.val) (f y) then 0 else μ y := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        intro y _ _
        split
        · exact le_rfl
        · exact hμ.1 y
      _ ≤ (k : ℝ) * ((k - 1 : ℕ) : ℝ) * (1 - lagrangian P) :=
        compatibility_missing_mass_le_of_optimal f hμ hopt (hpos x)
      _ ≤ ε := hdeficit
  exact exists_symmetric_mixingKernel hμ.restrictSupport hpos
    (fun x y => Compatible E (f x.val) (f y.val)) hsym hε hε3 hrow

end SingletonTransfer.Palette
