module

public import SingletonTransfer.Weighted.FiniteRounding

/-! Exact independent product laws under currying and disjoint coordinate blocks. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.WeightedKernel

open scoped BigOperators

universe u v w z
variable {I : Type u} {J : Type v} {A : Type w}
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype A]

theorem mean_nested_pi_laws (μ : I → J → A → ℝ) (g : (I × J → A) → ℝ) :
    mean (piWeight (fun i => piWeight (μ i))) (fun x => g (Function.uncurry x)) =
      mean (piWeight (fun ij : I × J => μ ij.1 ij.2)) g := by
  unfold mean
  apply Fintype.sum_equiv (Equiv.curry I J A).symm
  intro x
  congr 1
  simp only [piWeight, Fintype.prod_prod_type]
  rfl

theorem mean_disjoint_blocks {K : Type z} [Fintype K] [DecidableEq K]
    (μ : K → A → ℝ) (hμ : ∀ k, Palette.IsProbabilityWeight (μ k))
    (s : I × J ↪ K) (R : I → (J → A) → ℝ) :
    mean (piWeight μ) (fun x => ∏ i, R i (fun j => x (s (i,j)))) =
      ∏ i, mean (piWeight (fun j => μ (s (i,j)))) (R i) := by
  calc
    _ = mean (piWeight (fun ij : I × J => μ (s ij)))
        (fun y => ∏ i, R i (fun j => y (i,j))) :=
      mean_restrict_injective μ hμ s s.injective
        (fun y : I × J → A => ∏ i, R i (fun j => y (i,j)))
    _ = mean (piWeight (fun i => piWeight (fun j => μ (s (i,j)))))
        (fun x => ∏ i, R i (x i)) :=
      (mean_nested_pi_laws (fun i j => μ (s (i,j)))
        (fun y => ∏ i, R i (fun j => y (i,j)))).symm
    _ = _ := mean_pi_product (fun i => piWeight (fun j => μ (s (i,j)))) R

end SingletonTransfer.WeightedKernel
