module

public import SingletonTransfer.Palette.CoordinateDeletion
public import SingletonTransfer.Weighted.NormalizedRestriction

/-!
# Literal missing rectangles in a prescribed coordinate link

A rectangle allowed by a superrelation can lose only the actual coordinate
mass deleted from that superrelation. Normalizing a data square divides
this precise loss by the square of its actual color mass.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Palette

open scoped BigOperators
open WeightedKernel

universe u
variable {V : Type u} [Fintype V]

attribute [local instance] Classical.propDecidable

theorem rectangle_missing_mass_le (P T : Palette 3 V) (hPT : P.tuples ⊆ T.tuples)
    {μ : V → ℝ} (hμ : ∀ x, 0 ≤ μ x) (R S : Finset V) (s : Fin 3) (x : V)
    (hallowed : ∀ y ∈ R, ∀ z ∈ S, Fin.insertNth s x ![y, z] ∈ T.tuples) :
    (∑ y ∈ R, ∑ z ∈ S, if Fin.insertNth s x ![y, z] ∉ P.tuples
      then μ y * μ z else 0) ≤ conditionalDegree T μ s x - conditionalDegree P μ s x := by
  classical
  rw [← conditionalDegree_deletion T P hPT, conditionalDegree_three_eq]
  let F (y z : V) : ℝ := if Fin.insertNth s x ![y, z] ∈ (deletionPalette T P).tuples
    then μ y * μ z else 0
  have hF (y z : V) : 0 ≤ F y z := by
    dsimp only [F]
    split
    · exact mul_nonneg (hμ y) (hμ z)
    · exact le_rfl
  have he : (∑ y ∈ R, ∑ z ∈ S, if Fin.insertNth s x ![y, z] ∉ P.tuples
      then μ y * μ z else 0) = ∑ y ∈ R, ∑ z ∈ S, F y z := by
    apply Finset.sum_congr rfl
    intro y hy
    apply Finset.sum_congr rfl
    intro z hz
    dsimp only [F]
    simp only [deletionPalette, Finset.mem_sdiff, hallowed y hy z hz, true_and]
  rw [he]
  calc
    _ ≤ ∑ y ∈ R, ∑ z : V, F y z := by
      apply Finset.sum_le_sum
      intro y _
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
        (fun z _ _ => hF y z)
    _ ≤ ∑ y : V, ∑ z : V, F y z :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ R)
        (fun y _ _ => Finset.sum_nonneg fun z _ => hF y z)

theorem square_missing_probability_mul_mass_le (P T : Palette 3 V)
    (hPT : P.tuples ⊆ T.tuples) {μ : V → ℝ} (hμ : ∀ x, 0 ≤ μ x)
    (C : Finset V) (hC : 0 < mass μ C) (s : Fin 3) (x : V)
    (hallowed : ∀ y ∈ C, ∀ z ∈ C, Fin.insertNth s x ![y, z] ∈ T.tuples) :
    mass μ C ^ 2 * mean (piWeight (fun _ : Fin 2 => normalizedRestriction μ C))
      (fun a => if Fin.insertNth s x ![(a 0).val, (a 1).val] ∉ P.tuples
        then (1 : ℝ) else 0) ≤
      conditionalDegree T μ s x - conditionalDegree P μ s x := by
  rw [normalized_pair_mean_mul_mass_sq μ C hC.ne'
    (fun y z => if Fin.insertNth s x ![y, z] ∉ P.tuples then (1 : ℝ) else 0)]
  simp only [mul_ite, mul_one, mul_zero]
  exact rectangle_missing_mass_le P T hPT hμ C C s x hallowed

theorem missing_rectangle_mass_le (P T : Palette 3 V) (hPT : P.tuples ⊆ T.tuples)
    {μ : V → ℝ} (hμ : ∀ x, 0 ≤ μ x) (R S : Finset V) (s : Fin 3) (x : V)
    (hallowed : ∀ y ∈ R, ∀ z ∈ S, Fin.insertNth s x ![y, z] ∈ T.tuples)
    (hmissing : ∀ y ∈ R, ∀ z ∈ S, Fin.insertNth s x ![y, z] ∉ P.tuples) :
    mass μ R * mass μ S ≤ conditionalDegree T μ s x - conditionalDegree P μ s x := by
  have h := rectangle_missing_mass_le P T hPT hμ R S s x hallowed
  have he : (∑ y ∈ R, ∑ z ∈ S, if Fin.insertNth s x ![y, z] ∉ P.tuples
      then μ y * μ z else 0) = mass μ R * mass μ S := by
    rw [mass, mass, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro y hy
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z hz
    exact ite_eq_left (hmissing y hy z hz)
  rwa [he] at h

end SingletonTransfer.Palette
