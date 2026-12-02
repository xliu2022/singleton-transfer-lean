module

public import SingletonTransfer.Weighted.IndependentMarginals
public import SingletonTransfer.Weighted.CoordinateBudgetBasic

/-!
# Actual finite law distances and product replacement

All distances are finite sums of absolute differences. Their product bound
is proved from the common subprobability law given by coordinatewise minima,
so no coupling or convergence hypothesis is imported as an assumption.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.WeightedKernel

open scoped BigOperators

universe u v
attribute [local instance] Classical.propDecidable

variable {A : Type u} [Fintype A]

def lawDistance (μ ν : A → ℝ) : ℝ := ∑ x, |μ x - ν x|

theorem lawDistance_nonneg (μ ν : A → ℝ) : 0 ≤ lawDistance μ ν :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem lawDistance_comm (μ ν : A → ℝ) : lawDistance μ ν = lawDistance ν μ := by
  apply Finset.sum_congr rfl
  intro x _
  exact abs_sub_comm _ _

theorem lawDistance_triangle (μ ν ξ : A → ℝ) :
    lawDistance μ ξ ≤ lawDistance μ ν + lawDistance ν ξ := by
  unfold lawDistance
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun x _ => abs_sub_le _ _ _

theorem abs_mean_sub_le_lawDistance (μ ν f : A → ℝ)
    (hf : ∀ x, |f x| ≤ 1) : |mean μ f - mean ν f| ≤ lawDistance μ ν := by
  have heq : mean μ f - mean ν f = ∑ x, (μ x - ν x) * f x := by
    simp only [mean, sub_mul, Finset.sum_sub_distrib]
  rw [heq]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro x _
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hf x)

theorem abs_mass_sub_le_lawDistance (μ ν : A → ℝ) (S : Finset A) :
    |mass μ S - mass ν S| ≤ lawDistance μ ν := by
  rw [← mean_indicator, ← mean_indicator]
  apply abs_mean_sub_le_lawDistance
  intro x
  unfold indicator
  split_ifs <;> norm_num

theorem lawDistance_eq_sum_sub_min (μ ν : A → ℝ) :
    lawDistance μ ν = (∑ x, μ x) + (∑ x, ν x) - 2 * ∑ x, min (μ x) (ν x) := by
  have hpoint (x : A) : |μ x - ν x| = μ x + ν x - 2 * min (μ x) (ν x) := by
    by_cases h : μ x ≤ ν x
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · have h' := le_of_not_ge h
      rw [min_eq_right h', abs_of_nonneg (sub_nonneg.mpr h')]
      ring
  simp only [lawDistance, hpoint, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.mul_sum]

theorem lawDistance_probability_eq {μ ν : A → ℝ}
    (hμ : Palette.IsProbabilityWeight μ) (hν : Palette.IsProbabilityWeight ν) :
    lawDistance μ ν = 2 * (1 - ∑ x, min (μ x) (ν x)) := by
  rw [lawDistance_eq_sum_sub_min, hμ.2, hν.2]
  ring

theorem lawDistance_pushWeight_le {B : Type v} [Fintype B]
    (f : A → B) (μ ν : A → ℝ) :
    lawDistance (Palette.pushWeight f μ) (Palette.pushWeight f ν) ≤ lawDistance μ ν := by
  unfold lawDistance
  simp only [Palette.pushWeight, Finset.sum_filter, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ b, ∑ a, |(if f a = b then μ a else 0) - (if f a = b then ν a else 0)| :=
      Finset.sum_le_sum fun b _ => Finset.abs_sum_le_sum_abs _ _
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      have hpoint (b : B) :
          |(if f a = b then μ a else 0) - (if f a = b then ν a else 0)| =
            if f a = b then |μ a - ν a| else 0 := by
        by_cases hb : f a = b <;> simp only [hb, ite_true, ite_false, sub_self, abs_zero]
      simp_rw [hpoint]
      simp

variable {J : Type u} {X : J → Type v} [Fintype J] [DecidableEq J]
  [∀ i, Fintype (X i)]

/-- Replacing independent finite coordinate laws costs at most the sum
of their actual distances, with no dependence on their alphabet sizes. -/
theorem lawDistance_pi_le {μ ν : ∀ i, X i → ℝ}
    (hμ : ∀ i, Palette.IsProbabilityWeight (μ i))
    (hν : ∀ i, Palette.IsProbabilityWeight (ν i)) :
    lawDistance (piWeight μ) (piWeight ν) ≤ ∑ i, lawDistance (μ i) (ν i) := by
  let a (i : J) : ℝ := ∑ x, min (μ i x) (ν i x)
  have ha0 (i : J) : 0 ≤ a i :=
    Finset.sum_nonneg fun x _ => le_min ((hμ i).1 x) ((hν i).1 x)
  have ha1 (i : J) : a i ≤ 1 := by
    calc
      _ ≤ ∑ x, μ i x := Finset.sum_le_sum fun x _ => min_le_left _ _
      _ = 1 := (hμ i).2
  have hp := CoordinateBudget.one_sub_sum_le_prod_one_sub Finset.univ (fun i => 1-a i)
    (fun i _ => sub_nonneg.mpr (ha1 i)) (fun i _ => by linarith only [ha0 i])
  simp only [sub_sub_cancel] at hp
  have hmin (x : ∀ i, X i) : piWeight (fun i y => min (μ i y) (ν i y)) x ≤
      min (piWeight μ x) (piWeight ν x) := by
    apply le_min
    · exact Finset.prod_le_prod₀
        (fun i _ => le_min ((hμ i).1 (x i)) ((hν i).1 (x i)))
        (fun _ _ => min_le_left _ _)
    · exact Finset.prod_le_prod₀
        (fun i _ => le_min ((hμ i).1 (x i)) ((hν i).1 (x i)))
        (fun _ _ => min_le_right _ _)
  have hsum : (∏ i, a i) ≤ ∑ x, min (piWeight μ x) (piWeight ν x) := by
    rw [show (∏ i, a i) = ∑ x : ∀ i, X i,
        piWeight (fun i y => min (μ i y) (ν i y)) x from
      Fintype.prod_sum (fun i y => min (μ i y) (ν i y))]
    exact Finset.sum_le_sum fun x _ => hmin x
  have hright : (∑ i, lawDistance (μ i) (ν i)) = 2 * ∑ i, (1-a i) := by
    simp only [lawDistance_probability_eq (hμ _) (hν _), a, Finset.mul_sum]
  rw [lawDistance_probability_eq (isProbabilityWeight_pi hμ) (isProbabilityWeight_pi hν), hright]
  linarith only [hp, hsum]

end SingletonTransfer.WeightedKernel
