module

public import SingletonTransfer.Weighted.PiKernel
public import SingletonTransfer.Weighted.IndependentSets
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

/-!
# Coverage by coordinate slices

The union consists of actual tuples whose value belongs to a selected set
in at least one coordinate. Its complement is a product of coordinate
complements, and its mass is computed by finite product sums.
-/

@[expose] public section

namespace SingletonTransfer.WeightedKernel

open scoped BigOperators

universe u v

theorem mass_compl_eq_one_sub {Y : Type v} [Fintype Y] [DecidableEq Y]
    {μ : Y → ℝ} (hμ : Palette.IsProbabilityWeight μ) (S : Finset Y) :
    mass μ Sᶜ = 1 - mass μ S := by
  have hsplit := Finset.sum_add_sum_compl S μ
  change mass μ S + mass μ Sᶜ = ∑ y, μ y at hsplit
  rw [hμ.2] at hsplit
  linarith only [hsplit]

variable {ι : Type u} {X : ι → Type v} [Fintype ι] [DecidableEq ι]
  [∀ i, Fintype (X i)]

noncomputable def coordinateSliceUnion (S : ∀ i, Finset (X i)) :
    Finset (∀ i, X i) := by
  classical
  exact Finset.univ.filter fun t => ∃ i, t i ∈ S i

@[simp] theorem mem_coordinateSliceUnion (S : ∀ i, Finset (X i))
    (t : ∀ i, X i) : t ∈ coordinateSliceUnion S ↔ ∃ i, t i ∈ S i := by
  classical
  simp [coordinateSliceUnion]

/-- The mass of the actual union of the selected coordinate slices. -/
theorem mass_coordinateSliceUnion {μ : ∀ i, X i → ℝ}
    (hμ : ∀ i, Palette.IsProbabilityWeight (μ i)) (S : ∀ i, Finset (X i)) :
    mass (piWeight μ) (coordinateSliceUnion S) =
      1 - ∏ i, (1 - mass (μ i) (S i)) := by
  classical
  have hpoint (t : ∀ i, X i) :
      (if t ∉ coordinateSliceUnion S then piWeight μ t else 0) =
        ∏ i, (if t i ∉ S i then μ i (t i) else 0) := by
    simp only [Fintype.prod_ite_zero, piWeight, mem_coordinateSliceUnion, not_exists]
  have hcomplement :
      mass (piWeight μ) (coordinateSliceUnion S)ᶜ =
        ∏ i, mass (μ i) (S i)ᶜ := by
    calc
      mass (piWeight μ) (coordinateSliceUnion S)ᶜ =
          ∑ t, (if t ∉ coordinateSliceUnion S then piWeight μ t else 0) := by
            simp only [mass, ← Finset.mem_compl, Finset.sum_ite_mem,
              Finset.univ_inter]
      _ = ∑ t : ∀ i, X i, ∏ i, (if t i ∉ S i then μ i (t i) else 0) :=
        Finset.sum_congr rfl fun t _ => hpoint t
      _ = ∏ i, ∑ x : X i, (if x ∉ S i then μ i x else 0) :=
        (Fintype.prod_sum (fun i x => if x ∉ S i then μ i x else 0)).symm
      _ = ∏ i, mass (μ i) (S i)ᶜ := by
        apply Finset.prod_congr rfl
        intro i _
        simp only [mass, ← Finset.mem_compl, Finset.sum_ite_mem,
          Finset.univ_inter]
  have hnormalized : mass (piWeight μ) (coordinateSliceUnion S)ᶜ =
      ∏ i, (1 - mass (μ i) (S i)) := by
    rw [hcomplement]
    exact Finset.prod_congr rfl fun i _ => mass_compl_eq_one_sub (hμ i) (S i)
  have htotal := mass_compl_eq_one_sub (isProbabilityWeight_pi hμ)
    (coordinateSliceUnion S)
  linarith only [hnormalized, htotal]

/-- Near-complete slice coverage is exactly the complementary product bound. -/
theorem coordinateSliceUnion_mass_ge_iff {μ : ∀ i, X i → ℝ}
    (hμ : ∀ i, Palette.IsProbabilityWeight (μ i)) (S : ∀ i, Finset (X i))
    {κ : ℝ} :
    1 - κ ≤ mass (piWeight μ) (coordinateSliceUnion S) ↔
      (∏ i, (1 - mass (μ i) (S i))) ≤ κ := by
  rw [mass_coordinateSliceUnion hμ S]
  constructor <;> intro h <;> linarith only [h]

end SingletonTransfer.WeightedKernel
