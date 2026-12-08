module

public import SingletonTransfer.Structure.HomProfiles
public import SingletonTransfer.Weighted.Sections
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Inclusion--exclusion for actual finite binary observations

The input moments are probabilities that every coordinate in a finite set
is present.  The finite transform recovers the probability of each exact
binary configuration.  The identity is proved pointwise before averaging.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.InducedProfile

open WeightedKernel
open scoped BigOperators
attribute [local instance] Classical.propDecidable

universe u v
variable {E : Type u} [Fintype E] [DecidableEq E]

def atomWeight (m : Finset E → ℝ) (A : Finset E) : ℝ :=
  ∑ S ∈ (Finset.univ \ A).powerset, (-1 : ℝ)^S.card * m (A ∪ S)

omit [Fintype E] in
theorem prod_membership (A B : Finset E) :
    (∏ e ∈ A, if e ∈ B then (1 : ℝ) else 0) = if A ⊆ B then 1 else 0 := by
  by_cases h : A ⊆ B
  · rw [ite_eq_left h]
    exact Finset.prod_eq_one fun e he => ite_eq_left (h he)
  · rw [ite_eq_right h]
    obtain ⟨e, heA, heB⟩ := Finset.not_subset.mp h
    exact Finset.prod_eq_zero heA (ite_eq_right heB)

omit [Fintype E] in
theorem indicator_union (A S B : Finset E) :
    (if A ∪ S ⊆ B then (1 : ℝ) else 0) =
      (if A ⊆ B then (1 : ℝ) else 0) * (if S ⊆ B then (1 : ℝ) else 0) := by
  by_cases ha : A ⊆ B <;> by_cases hs : S ⊆ B <;>
    simp only [Finset.union_subset_iff, ha, hs, and_self, and_true, and_false,
      ite_true, ite_false, one_mul, zero_mul, mul_zero]

/-- Finite inclusion--exclusion recovers exactly one observed subset. -/
theorem atomWeight_of_observation (A B : Finset E) :
    atomWeight (fun S => if S ⊆ B then (1 : ℝ) else 0) A =
      if A = B then 1 else 0 := by
  have hexp : (∏ e ∈ (Finset.univ \ A),
      (1 - if e ∈ B then (1 : ℝ) else 0)) =
      ∑ S ∈ (Finset.univ \ A).powerset,
        (-1 : ℝ)^S.card * (if S ⊆ B then (1 : ℝ) else 0) := by
    rw [Finset.prod_sub]
    simp only [Finset.prod_const_one, mul_one, prod_membership]
  have he : atomWeight (fun S => if S ⊆ B then (1 : ℝ) else 0) A =
      (if A ⊆ B then (1 : ℝ) else 0) *
        ∏ e ∈ (Finset.univ \ A), (1 - if e ∈ B then (1 : ℝ) else 0) := by
    rw [hexp, Finset.mul_sum]
    unfold atomWeight
    apply Finset.sum_congr rfl
    intro S _
    dsimp only
    rw [indicator_union]
    ring
  rw [he]
  by_cases hab : A = B
  · subst B
    rw [ite_eq_left (Finset.Subset.refl A), ite_eq_left rfl, one_mul]
    apply Finset.prod_eq_one
    intro e he
    rw [ite_eq_right (Finset.mem_sdiff.mp he).2]
    ring
  · rw [ite_eq_right hab]
    by_cases hsub : A ⊆ B
    · rw [ite_eq_left hsub, one_mul]
      have hba : ¬ B ⊆ A := fun h => hab (Finset.Subset.antisymm hsub h)
      obtain ⟨e, heB, heA⟩ := Finset.not_subset.mp hba
      apply Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, heA⟩)
      rw [ite_eq_left heB]
      ring
    · rw [ite_eq_right hsub, zero_mul]

/-- Averaging the pointwise identity works for any actual finite weights;
positivity and normalization can subsequently use their probability law. -/
theorem atomWeight_mean {X : Type v} [Fintype X]
    (w : X → ℝ) (obs : X → Finset E) (A : Finset E) :
    atomWeight (fun S => mean w (fun x => if S ⊆ obs x then (1 : ℝ) else 0)) A =
      mean w (fun x => if A = obs x then (1 : ℝ) else 0) := by
  unfold atomWeight mean
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  have he := atomWeight_of_observation A (obs x)
  unfold atomWeight at he
  rw [← he, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S _
  ring

theorem continuous_atomWeight (A : Finset E) :
    Continuous (fun m : Finset E → ℝ => atomWeight m A) := by
  unfold atomWeight
  fun_prop

end SingletonTransfer.Structure.InducedProfile
