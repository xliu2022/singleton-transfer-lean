module

public import SingletonTransfer.Regularity.WeightedCellResampling
public import SingletonTransfer.Regularity.ProductCutRegularity

/-!
# Actual product-cell tensors with probability laws at every label

The step tensor is the expectation under the actual conditional coordinate
laws. Zero-mass labels receive the ambient law. This agrees with ordinary
conditional expectation wherever the ambient measure is nonzero, hence
retains every product-cut approximation exactly.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Regularity.TypedProductPartition

open WeightedKernel
open scoped BigOperators

universe u v
attribute [local instance] Classical.propDecidable

variable {J : Type u} {X : J → Type v} [Fintype J] [DecidableEq J]
  [∀ i, Fintype (X i)]

theorem cellMass_profile (P : TypedProductPartition J X) (μ : ∀ i, X i → ℝ)
    (a : ∀ i, Fin (P i).size) :
    cellMass (piWeight μ) P.profile a = ∏ i, cellMass (μ i) (P i).label (a i) := by
  have hpoint (x : ∀ i, X i) :
      (if P.profile x = a then piWeight μ x else 0) =
        ∏ i, (if (P i).label (x i) = a i then μ i (x i) else 0) := by
    simp only [Fintype.prod_ite_zero, profile, funext_iff, piWeight]
  simp only [cellMass, Palette.pushWeight, Finset.sum_filter]
  calc
    _ = ∑ x : ∀ i, X i, ∏ i,
        (if (P i).label (x i) = a i then μ i (x i) else 0) := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : P.profile x = a <;>
        simpa only [hx, ite_true, ite_false] using hpoint x
    _ = ∏ i, ∑ x : X i, (if (P i).label x = a i then μ i x else 0) :=
      (Fintype.prod_sum (fun i x => if (P i).label x = a i then μ i x else 0)).symm
    _ = _ := by
      apply Finset.prod_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : (P i).label x = a i <;> simp only [hx, ite_true, ite_false]

theorem cellMass_mul_pi_resampleWeight (P : TypedProductPartition J X)
    {μ : ∀ i, X i → ℝ} (hμ : ∀ i, Palette.IsProbabilityWeight (μ i))
    (a : ∀ i, Fin (P i).size) (x : ∀ i, X i) :
    cellMass (piWeight μ) P.profile a *
      piWeight (fun i => resampleWeight (μ i) (P i).label (a i)) x =
        if P.profile x = a then piWeight μ x else 0 := by
  rw [cellMass_profile, piWeight, ← Finset.prod_mul_distrib]
  simp only [cellMass_mul_resampleWeight (hμ _).1]
  by_cases hx : P.profile x = a
  · have hi : ∀ i, (P i).label (x i) = a i := fun i => congrFun hx i
    simp only [hi, ite_true, hx, piWeight]
  · have hnot : ¬ ∀ i, (P i).label (x i) = a i := fun h => hx (funext h)
    obtain ⟨i, hi⟩ := not_forall.mp hnot
    rw [ite_eq_right hx]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

def resampledProfile (P : TypedProductPartition J X) (μ : ∀ i, X i → ℝ)
    (f : (∀ i, X i) → ℝ) (a : ∀ i, Fin (P i).size) : ℝ :=
  mean (piWeight (fun i => resampleWeight (μ i) (P i).label (a i))) f

def resampledStep (P : TypedProductPartition J X) (μ : ∀ i, X i → ℝ)
    (f : (∀ i, X i) → ℝ) (x : ∀ i, X i) : ℝ :=
  P.resampledProfile μ f (P.profile x)

theorem resampledProfile_mem_Icc (P : TypedProductPartition J X)
    {μ : ∀ i, X i → ℝ} (hμ : ∀ i, Palette.IsProbabilityWeight (μ i))
    {f : (∀ i, X i) → ℝ} (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    (a : ∀ i, Fin (P i).size) : P.resampledProfile μ f a ∈ Set.Icc (0 : ℝ) 1 := by
  have hp := isProbabilityWeight_pi (fun i => isProbabilityWeight_resampleWeight (hμ i) (P i).label (a i))
  constructor
  · exact mean_nonneg hp.1 (fun x => (hf x).1)
  · exact (mean_mono hp.1 (fun x => (hf x).2)).trans_eq (mean_const hp 1)

theorem cellMass_mul_resampledProfile (P : TypedProductPartition J X)
    {μ : ∀ i, X i → ℝ} (hμ : ∀ i, Palette.IsProbabilityWeight (μ i))
    (f : (∀ i, X i) → ℝ) (a : ∀ i, Fin (P i).size) :
    cellMass (piWeight μ) P.profile a * P.resampledProfile μ f a =
      cellTotal (piWeight μ) P.profile f a := by
  unfold resampledProfile mean
  rw [Finset.mul_sum]
  simp only [← mul_assoc, cellMass_mul_pi_resampleWeight P hμ a]
  simp only [cellTotal, Palette.pushWeight, Finset.sum_filter, ite_mul, zero_mul]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : P.profile x = a <;> simp only [hx, ite_true, ite_false]

theorem resampledStep_eq_step_of_mass_ne_zero (P : TypedProductPartition J X)
    {μ : ∀ i, X i → ℝ} (hμ : ∀ i, Palette.IsProbabilityWeight (μ i))
    (f : (∀ i, X i) → ℝ) (x : ∀ i, X i)
    (hx : piWeight μ x ≠ 0) : P.resampledStep μ f x = P.step μ f x := by
  have hp := (isProbabilityWeight_pi hμ).1
  have hmass : cellMass (piWeight μ) P.profile (P.profile x) ≠ 0 := by
    exact ne_of_gt ((lt_of_le_of_ne (hp x) (Ne.symm hx)).trans_le
      (weight_le_cellMass hp P.profile x))
  change P.resampledProfile μ f (P.profile x) =
    cellTotal (piWeight μ) P.profile f (P.profile x) /
      cellMass (piWeight μ) P.profile (P.profile x)
  apply (eq_div_iff hmass).mpr
  simpa only [mul_comm] using P.cellMass_mul_resampledProfile hμ f (P.profile x)

theorem inner_resampledStep_eq_step (P : TypedProductPartition J X)
    {μ : ∀ i, X i → ℝ} (hμ : ∀ i, Palette.IsProbabilityWeight (μ i))
    (f g : (∀ i, X i) → ℝ) :
    inner (piWeight μ) (fun x => f x - P.resampledStep μ f x) g =
      inner (piWeight μ) (fun x => f x - P.step μ f x) g := by
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : piWeight μ x = 0
  · simp only [hx, zero_mul]
  · dsimp only
    rw [P.resampledStep_eq_step_of_mass_ne_zero hμ f x hx]

theorem resampledStep_cut_bound (P : TypedProductPartition J X)
    {μ : ∀ i, X i → ℝ} (hμ : ∀ i, Palette.IsProbabilityWeight (μ i))
    {f : (∀ i, X i) → ℝ} {ε : ℝ}
    (hcut : ProductCutBound μ (fun x => f x - P.step μ f x) ε) :
    ProductCutBound μ (fun x => f x - P.resampledStep μ f x) ε := by
  intro Z
  rw [P.inner_resampledStep_eq_step hμ f]
  exact hcut Z

end SingletonTransfer.Regularity.TypedProductPartition
