module

public import SingletonTransfer.Palette.ShadowSelectorLeak
public import SingletonTransfer.Palette.RootSectionProbability
public import SingletonTransfer.Weighted.ShadowSectionBudget

/-!
# Uniform root probability of actual star colors

Every primary fiber has positive mass above a second threshold. The
exceptional-section budget converts this into a uniform estimate on each
unlabelled factor color in the actual product homomorphism.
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

theorem rootLineEvent_mass_le_of_primary_sections {μ : ∀ i, X i → ℝ}
    {K : ∀ i, X i → X i → ℝ} {r M b δ τ ℓ q : ℝ}
    (hμ : ∀ i, IsProbabilityWeight (μ i))
    (hK : ∀ i, DoublyStochastic (μ i) (K i)) (hKpos : ∀ i x y, 0 ≤ K i x y)
    (hmean : ∀ i, MeanZeroBound (μ i) (K i) r)
    (hsupport : ∀ i, Supported (P i).Compatible (K i))
    (φ : Hom (pi P) T) (R : Finset W) (hR : NoRepeatedRoots T R)
    (j : ι) (L : Finset R) (hq : (R.card : ℝ) ≤ q)
    (hr : 0 ≤ r) (hM : 0 < M) (hτ : 0 < τ) (hℓ : 0 < ℓ)
    (hsmall : ℓ ≤ δ - r ^ 2 / M - b * τ)
    (hshadow : ∀ a, mass (μ j) ((P j).shadowNonneighbors a) ≤ b)
    (hheavy : ∀ z ∈ L, δ < mass (piWeight μ) (productRootFiber φ z.val))
    (hanchor : ∀ z ∈ L, ∃ a, M ≤ productRootSectionMass μ φ z.val j a)
    (x : X j) (hstar : ∀ z : R, productRootSectionMass μ φ z.val j x ≤ r) :
    mass (piWeight (fun i : {i // i ≠ j} => μ i)) (rootLineEvent φ R j x) ≤
      ((R.card : ℝ) - L.card) * r + q * (r ^ 2 / τ) + (b / ℓ) * r := by
  classical
  let p : R → X j → ℝ := fun z a => productRootSectionMass μ φ z.val j a
  let H : R → Finset (X j) := fun z => rootSectionSet μ φ z.val j τ
  have hhigh (z : R) (hz : z ∈ L) :
      ℓ ≤ mean (μ j) (fun a => if a ∈ H z then p z a else 0) := by
    obtain ⟨a, ha⟩ := hanchor z hz
    have hleak := productRootFiber_leak_le hμ hK hKpos hmean hsupport φ hR z.property
      j hM hτ.le ha (hshadow a)
    have hid : mass (piWeight μ) ((productRootFiber φ z.val).filter
        fun y => y j ∉ H z) = mean (μ j) (fun a => if a ∉ H z then p z a else 0) := by
      convert mass_filter_coordinate_eq_sum hμ (productRootFiber φ z.val) j
        (fun a => a ∉ H z) using 1
      · congr 1
        ext y
        simp only [Finset.mem_filter]
      · unfold mean
        apply Finset.sum_congr rfl
        intro c _
        congr 1
        dsimp only
        split_ifs <;> rfl
    have htotal : mean (μ j) (fun a => if a ∈ H z then p z a else 0) +
        mean (μ j) (fun a => if a ∉ H z then p z a else 0) =
        mass (piWeight μ) (productRootFiber φ z.val) := by
      rw [mass_eq_sum_coordinateSection hμ (productRootFiber φ z.val) j]
      unfold mean
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro c _
      by_cases hc : c ∈ H z <;> simp only [hc, ite_true, ite_false,
        not_true_eq_false, not_false_eq_true, mul_zero, zero_add, add_zero]
      all_goals rfl
    have hleak' : mean (μ j) (fun a => if a ∉ H z then p z a else 0) ≤ r ^ 2 / M + b * τ := by
      rw [← hid]
      exact hleak
    have hh := hheavy z hz
    linarith only [hsmall, htotal, hleak', hh]
  have hbound := sum_sections_at_star_le (hμ j) (P j).Cooccurs p
    (fun z a => productRootSectionMass_nonneg hμ φ j a)
    (fun a => sum_productRootSectionMass_le_one hμ φ R j a) L H
    (by simpa only [Fintype.card_coe] using hq) hℓ hτ hr
    (fun z hz => by
      convert hhigh z hz using 1
      congr 1
      funext a
      split_ifs <;> rfl)
    (fun z a ha => (mem_rootSectionSet μ φ z.val j τ a).mp ha)
    (fun z a b hab => productRootSectionMass_mul_le hμ hK hKpos hmean
      hsupport φ hR z.property j hab) x hstar (hshadow x)
  rw [← sum_productRootSectionMass]
  simpa only [Fintype.card_coe] using hbound

end SingletonTransfer.WeightedKernel
