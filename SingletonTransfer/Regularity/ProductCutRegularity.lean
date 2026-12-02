module

public import SingletonTransfer.Regularity.TypedProductPartition
public import SingletonTransfer.Regularity.TwoScaleFaceRegularity

/-!
# Genuine finite weighted product-cut approximation

The partition bound depends only on the requested error. Each failed box
test is made measurable by doubling each coordinate's actual labels and
pays the square of its discrepancy in conditional-average energy.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Regularity

open WeightedKernel
open scoped BigOperators

universe u v
attribute [local instance] Classical.propDecidable

variable {J : Type u} {X : J → Type v} [Fintype J] [DecidableEq J]
  [∀ i, Fintype (X i)]

/-- The finite product-cut bound tests every actual box of coordinate sets. -/
def ProductCutBound (μ : ∀ i, X i → ℝ) (f : (∀ i, X i) → ℝ) (ε : ℝ) : Prop :=
  ∀ Z : ∀ i, Finset (X i),
    |inner (piWeight μ) f (indicator (Fintype.piFinset Z))| ≤ ε

namespace TypedProductPartition

theorem exists_cut_refinement_or_energy (P : TypedProductPartition J X)
    {μ : ∀ i, X i → ℝ} (hμ : ∀ i, Palette.IsProbabilityWeight (μ i))
    (f : (∀ i, X i) → ℝ) {ε : ℝ} (hε : 0 < ε)
    {t : ℕ} (ht : ∀ i, (P i).size ≤ t) (n : ℕ) :
    ∃ Q : TypedProductPartition J X, Q.Refines P ∧
      (∀ i, (Q i).size ≤ t * 2^n) ∧
        (ProductCutBound μ (fun x => f x - Q.step μ f x) ε ∨
          ε^2 * (n : ℝ) ≤ Q.energy μ f) := by
  induction n with
  | zero =>
    refine ⟨P, Refines.refl P, ?_, Or.inr ?_⟩
    · simpa only [pow_zero, mul_one] using ht
    · simpa only [Nat.cast_zero, mul_zero] using
        P.energy_nonneg (fun i => (hμ i).1) f
  | succ n ih =>
    obtain ⟨Q, hQP, hsize, hout⟩ := ih
    by_cases hgood : ProductCutBound μ (fun x => f x - Q.step μ f x) ε
    · refine ⟨Q, hQP, ?_, Or.inl hgood⟩
      intro i
      exact (hsize i).trans (Nat.mul_le_mul_left t
        (Nat.pow_le_pow_right (by decide : 1 ≤ (2 : ℕ)) (Nat.le_succ n)))
    · have henergy := hout.resolve_left hgood
      obtain ⟨Z, hZ⟩ := not_forall.mp hgood
      have hstrict : ε < |inner (piWeight μ) (fun x => f x - Q.step μ f x)
          (indicator (Fintype.piFinset Z))| := lt_of_not_ge hZ
      have hsq : ε^2 ≤ (inner (piWeight μ) (fun x => f x - Q.step μ f x)
          (indicator (Fintype.piFinset Z)))^2 := by
        simpa only [sq_abs] using
          (sq_le_sq₀ hε.le (abs_nonneg _)).mpr hstrict.le
      have hgain := hsq.trans (Q.splitBox_discrepancy_sq_le_energy hμ f Z)
      refine ⟨Q.splitBox Z, (Q.splitBox_refines Z).trans hQP, ?_, Or.inr ?_⟩
      · intro i
        rw [splitBox_size, pow_succ, ← Nat.mul_assoc]
        exact Nat.mul_le_mul_right 2 (hsize i)
      · rw [Nat.cast_add, Nat.cast_one]
        nlinarith only [henergy, hgain]

end TypedProductPartition

/-- The colour bound is fixed before every finite probability space and
every actual bounded tensor, with no cardinality-dependent error choice. -/
theorem exists_product_cut_approximation {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : ℕ, 0 < Q ∧
      ∀ (J : Type u) [Fintype J] [DecidableEq J] (X : J → Type v)
        [∀ i, Fintype (X i)] (μ : ∀ i, X i → ℝ),
        (∀ i, Palette.IsProbabilityWeight (μ i)) →
        ∀ f : (∀ i, X i) → ℝ, (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) →
          ∃ P : TypedProductPartition J X, (∀ i, (P i).size ≤ Q) ∧
            ProductCutBound μ (fun x => f x - P.step μ f x) ε := by
  let n := energyStepCount 1 (ε^2)
  refine ⟨2^n, pow_pos (by decide) _, ?_⟩
  intro J _ _ X _ μ hμ f hf
  obtain ⟨P, _href, hsize, hcut | henergy⟩ :=
    TypedProductPartition.exists_cut_refinement_or_energy
      (TypedProductPartition.indiscrete : TypedProductPartition J X) hμ f hε
      (t := 1) (fun _ => le_rfl) n
  · exact ⟨P, by simpa only [one_mul] using hsize, hcut⟩
  · have hupper := henergy.trans (P.energy_le_one hμ hf)
    exact (not_le_of_gt (energyStepCount_spec 1 (sq_pos_of_pos hε))) hupper |>.elim

end SingletonTransfer.Regularity
