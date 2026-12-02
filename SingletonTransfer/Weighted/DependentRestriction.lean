module

public import SingletonTransfer.Weighted.Sections
public import Mathlib.Logic.Equiv.Prod

/-! # Exact marginals for a dependent family of independent coordinates -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.WeightedKernel

open scoped BigOperators

universe u v

variable {I : Type u} {X : I → Type v} [Fintype I] [DecidableEq I]
  [∀ i, Fintype (X i)]

theorem mean_restrict_subtype_pi (μ : ∀ i, X i → ℝ)
    (hμ : ∀ i, Palette.IsProbabilityWeight (μ i))
    (p : I → Prop) [DecidablePred p] (g : (∀ i : {i // p i}, X i.val) → ℝ) :
    mean (piWeight μ) (fun x => g (fun i => x i.val)) =
      mean (piWeight (fun i : {i // p i} => μ i.val)) g := by
  let E := Equiv.piEquivPiSubtypeProd p X
  have he : mean (piWeight μ) (fun x => g (fun i => x i.val)) =
      ∑ z : (∀ i : {i // p i}, X i.val) × (∀ i : {i // ¬ p i}, X i.val),
        (piWeight (fun i : {i // p i} => μ i.val) z.1 *
          piWeight (fun i : {i // ¬ p i} => μ i.val) z.2) * g z.1 := by
    apply Fintype.sum_equiv E
    intro x
    change (∏ i, μ i (x i)) * g (fun i => x i.val) =
      ((∏ i : {i // p i}, μ i.val (x i.val)) *
        ∏ i : {i // ¬ p i}, μ i.val (x i.val)) * g (fun i => x i.val)
    exact congrArg (fun z : ℝ => z * g (fun i => x i.val))
      (Fintype.prod_subtype_mul_prod_subtype p (fun i => μ i (x i))).symm
  rw [he, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  have hc := (isProbabilityWeight_pi (fun i : {i // ¬ p i} => hμ i.val)).2
  simp only [mul_right_comm, ← Finset.mul_sum, hc, mul_one]

end SingletonTransfer.WeightedKernel
