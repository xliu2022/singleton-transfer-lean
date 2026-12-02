module

public import SingletonTransfer.Palette.ShadowSelectorFibers
public import SingletonTransfer.Weighted.FilteredSetSections

/-!
# Root-fiber leakage outside a whole shadow slice

A heavy anchor bounds sections at its actual neighbors by mixing. At
nonneighbors, the chosen section threshold bounds the remaining mass.
This argument works at every nonnegative threshold, including the second
threshold used to control star colors uniformly.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.WeightedKernel

open scoped BigOperators
open Palette

universe u v w
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
  {X : ι → Type v} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
  {W : Type w} {P : ∀ i, Palette 3 (X i)} {T : Palette 3 W}

attribute [local instance] Classical.propDecidable

theorem productRootFiber_leak_le {μ : ∀ i, X i → ℝ}
    {K : ∀ i, X i → X i → ℝ} {r M b τ : ℝ}
    (hμ : ∀ i, IsProbabilityWeight (μ i))
    (hK : ∀ i, DoublyStochastic (μ i) (K i)) (hKpos : ∀ i x y, 0 ≤ K i x y)
    (hmean : ∀ i, MeanZeroBound (μ i) (K i) r)
    (hsupport : ∀ i, Supported (P i).Compatible (K i))
    (φ : Hom (pi P) T) {R : Finset W} (hR : NoRepeatedRoots T R) {z : W} (hz : z ∈ R)
    (j : ι) {a : X j} (hM : 0 < M) (hτ : 0 ≤ τ)
    (ha : M ≤ productRootSectionMass μ φ z j a)
    (hshadow : mass (μ j) ((P j).shadowNonneighbors a) ≤ b) :
    mass (piWeight μ) ((productRootFiber φ z).filter
      fun x => x j ∉ rootSectionSet μ φ z j τ) ≤ r ^ 2 / M + b * τ := by
  have hid : mass (piWeight μ) ((productRootFiber φ z).filter
      fun x => x j ∉ rootSectionSet μ φ z j τ) =
      ∑ c, μ j c * (if c ∉ rootSectionSet μ φ z j τ then
        productRootSectionMass μ φ z j c else 0) := by
    convert mass_filter_coordinate_eq_sum hμ (productRootFiber φ z) j
      (fun c => c ∉ rootSectionSet μ φ z j τ) using 1
    · congr 1
      ext x
      simp only [Finset.mem_filter]
    · apply Finset.sum_congr rfl
      intro c _
      congr 1
      split_ifs <;> rfl
  rw [hid]
  have hp (c : X j) :
      (if c ∉ rootSectionSet μ φ z j τ then productRootSectionMass μ φ z j c else 0) ≤
        r ^ 2 / M + if ¬ (P j).Cooccurs a c then τ else 0 := by
    by_cases hc : c ∈ rootSectionSet μ φ z j τ
    · rw [ite_eq_right (not_not.mpr hc)]
      exact add_nonneg (div_nonneg (sq_nonneg r) hM.le) (by split_ifs <;> positivity)
    · rw [ite_eq_left hc]
      by_cases hadj : (P j).Cooccurs a c
      · rw [ite_eq_right (not_not.mpr hadj), add_zero]
        exact productRootSectionMass_le_of_anchor_neighbor hμ hK hKpos hmean
          hsupport φ hR hz j hM ha hadj
      · rw [ite_eq_left hadj]
        have hc' : productRootSectionMass μ φ z j c ≤ τ :=
          le_of_not_gt (by simpa only [mem_rootSectionSet] using hc)
        exact hc'.trans (le_add_of_nonneg_left (div_nonneg (sq_nonneg r) hM.le))
  calc
    _ ≤ ∑ c, μ j c * (r ^ 2 / M + if ¬ (P j).Cooccurs a c then τ else 0) :=
      Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hp c) ((hμ j).1 c)
    _ = r ^ 2 / M + mass (μ j) ((P j).shadowNonneighbors a) * τ := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, (hμ j).2, one_mul,
        mul_ite, mul_zero, mass, shadowNonneighbors, Finset.sum_filter]
      rw [Finset.sum_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro c _
      split_ifs <;> ring
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right hshadow hτ)

end SingletonTransfer.WeightedKernel
