module

public import SingletonTransfer.Weighted.Sections
public import SingletonTransfer.Weighted.CoordinateSlices

/-!
# Finite weighted sections

The section at a coordinate value is a set in the complementary product.
Its mass agrees with the conditional average of the original indicator.
-/

@[expose] public section

namespace SingletonTransfer.WeightedKernel

open scoped BigOperators

universe u v w

section FiniteMass
variable {Y : Type v} [Fintype Y]

omit [Fintype Y] in
theorem mass_mono {μ : Y → ℝ} (hμ : ∀ y, 0 ≤ μ y)
    {S T : Finset Y} (hST : S ⊆ T) : mass μ S ≤ mass μ T :=
  Finset.sum_le_sum_of_subset_of_nonneg hST (fun y _ _ => hμ y)

omit [Fintype Y] in
theorem mass_union_le [DecidableEq Y] {μ : Y → ℝ} (hμ : ∀ y, 0 ≤ μ y)
    (S T : Finset Y) : mass μ (S ∪ T) ≤ mass μ S + mass μ T := by
  have hsum := (Finset.sum_union_inter (s₁ := S) (s₂ := T) (f := μ))
  change mass μ (S ∪ T) + mass μ (S ∩ T) = mass μ S + mass μ T at hsum
  linarith only [hsum, mass_nonneg hμ (S ∩ T)]

omit [Fintype Y] in
theorem mass_biUnion_le {Z : Type w} [DecidableEq Y]
    {μ : Y → ℝ} (hμ : ∀ y, 0 ≤ μ y) (s : Finset Z) (F : Z → Finset Y) :
    mass μ (s.biUnion F) ≤ ∑ z ∈ s, mass μ (F z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mass]
  | @insert z s hzs ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hzs]
    exact (mass_union_le hμ _ _).trans (add_le_add_right ih _)

end FiniteMass

variable {ι : Type u} {X : ι → Type v} [Fintype ι] [DecidableEq ι]
  [∀ i, Fintype (X i)]

noncomputable def coordinateSection (F : Finset (∀ i, X i)) (i : ι) (a : X i) :
    Finset (∀ j : {j // j ≠ i}, X j) := by
  classical
  exact Finset.univ.filter fun w => (Equiv.piSplitAt i X).symm (a, w) ∈ F

@[simp] theorem mem_coordinateSection (F : Finset (∀ i, X i)) (i : ι) (a : X i)
    (w : ∀ j : {j // j ≠ i}, X j) :
    w ∈ coordinateSection F i a ↔ (Equiv.piSplitAt i X).symm (a, w) ∈ F := by
  classical
  simp [coordinateSection]

theorem coordinateSection_mono {F G : Finset (∀ i, X i)} (hFG : F ⊆ G)
    (i : ι) (a : X i) : coordinateSection F i a ⊆ coordinateSection G i a := by
  intro w hw
  exact (mem_coordinateSection G i a w).mpr (hFG ((mem_coordinateSection F i a w).mp hw))

theorem mass_coordinateSection {μ : ∀ i, X i → ℝ}
    (hμ : ∀ i, Palette.IsProbabilityWeight (μ i))
    (F : Finset (∀ i, X i)) (i : ι) (a : X i) :
    mass (piWeight (fun j : {j // j ≠ i} => μ j)) (coordinateSection F i a) =
      coordinateMean μ (indicator F) i a := by
  classical
  rw [← mean_indicator, coordinateMean_eq_split hμ]
  congr 1
  funext w
  simp [indicator]

theorem mass_eq_sum_coordinateSection {μ : ∀ i, X i → ℝ}
    (hμ : ∀ i, Palette.IsProbabilityWeight (μ i))
    (F : Finset (∀ i, X i)) (i : ι) :
    mass (piWeight μ) F = ∑ a, μ i a *
      mass (piWeight (fun j : {j // j ≠ i} => μ j)) (coordinateSection F i a) := by
  simp_rw [mass_coordinateSection hμ]
  exact (mean_coordinateMean hμ (indicator F) i).trans (mean_indicator _ _) |>.symm

theorem mass_off_coordinate_le [∀ i, DecidableEq (X i)] {μ : ∀ i, X i → ℝ}
    (hμ : ∀ i, Palette.IsProbabilityWeight (μ i))
    (F : Finset (∀ i, X i)) (i : ι) (a : X i) {e : ℝ} (he : 0 ≤ e)
    (hsection : ∀ b, b ≠ a →
      mass (piWeight (fun j : {j // j ≠ i} => μ j)) (coordinateSection F i b) ≤ e) :
    mass (piWeight μ) (F.filter fun x => x i ≠ a) ≤ e := by
  classical
  rw [mass_eq_sum_coordinateSection hμ _ i]
  calc
    ∑ b, μ i b * mass (piWeight (fun j : {j // j ≠ i} => μ j))
        (coordinateSection (F.filter fun x => x i ≠ a) i b) ≤
        ∑ b, μ i b * e := by
      apply Finset.sum_le_sum
      intro b _
      apply mul_le_mul_of_nonneg_left _ ((hμ i).1 b)
      by_cases hba : b = a
      · subst b
        have hz : coordinateSection (F.filter fun x => x i ≠ a) i a = ∅ := by
          ext w
          simp [coordinateSection, Equiv.piSplitAt_symm_apply]
        simpa only [hz, mass, Finset.sum_empty] using he
      · exact (mass_mono (isProbabilityWeight_pi (fun j : {j // j ≠ i} => hμ j)).1
          (coordinateSection_mono (Finset.filter_subset _ _) i b)).trans (hsection b hba)
    _ = e := by rw [← Finset.sum_mul, (hμ i).2, one_mul]

end SingletonTransfer.WeightedKernel
