module

public import SingletonTransfer.Constructions.WeightedLinearConstraints
public import SingletonTransfer.Weighted.IndependentMarginals

/-! Fixing an arbitrary coordinate set and mixing its independent values is exact. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.WeightedKernel

open FiniteConstraints

universe u v
attribute [local instance] Classical.propDecidable
variable {I : Type u} {C : Type v} [Fintype I] [DecidableEq I] [Fintype C]

def maskSample (A : Finset I) (a x : I → C) : I → C :=
  fun i => if i ∈ A then a i else x i

omit [Fintype I] [Fintype C] in
theorem maskSample_eq_assemble (A : Finset I) (a x : I → C) :
    maskSample A a x = assemble A (fun i : A => a i.val) (fun i : Outside A => x i.val) := by
  funext i
  by_cases hi : i ∈ A
  · simp only [maskSample,assemble,ite_eq_left hi,dite_eq_left hi]
  · simp only [maskSample,assemble,ite_eq_right hi,dite_eq_right hi]

theorem mean_maskSample (μ : I → C → ℝ) (hμ : ∀ i, Palette.IsProbabilityWeight (μ i))
    (A : Finset I) (a : I → C) (f : (I → C) → ℝ) :
    mean (piWeight μ) (fun x => f (maskSample A a x)) =
      mean (piWeight (fun i : Outside A => μ i.val))
        (fun y => f (assemble A (fun i : A => a i.val) y)) := by
  simp_rw [maskSample_eq_assemble]
  exact mean_restrict_injective μ hμ (Subtype.val : Outside A → I) Subtype.val_injective
    (fun y => f (assemble A (fun i : A => a i.val) y))

theorem mean_maskSample_mixture (μ : I → C → ℝ) (hμ : ∀ i, Palette.IsProbabilityWeight (μ i))
    (A : Finset I) (f : (I → C) → ℝ) :
    mean (piWeight μ) (fun a => mean (piWeight μ) (fun x => f (maskSample A a x))) =
      mean (piWeight μ) f := by
  simp_rw [mean_maskSample μ hμ A]
  calc
    _ = mean (piWeight (fun i : A => μ i.val))
        (fun a => mean (piWeight (fun i : Outside A => μ i.val)) (fun y => f (assemble A a y))) :=
      mean_restrict_injective μ hμ (Subtype.val : A → I) Subtype.val_injective
        (fun a => mean (piWeight (fun i : Outside A => μ i.val)) (fun y => f (assemble A a y)))
    _ = _ := by rw [mean_swap]; exact (mean_assemble μ A f).symm

omit [Fintype I] [Fintype C] in
theorem maskSample_update_inside (A : Finset I) (a x : I → C) (i : I) (hi : i ∈ A) (c : C) :
    maskSample A a (Function.update x i c) = maskSample A a x := by
  funext j
  by_cases hj : j ∈ A
  · simp only [maskSample,hj,ite_true]
  · have hji : j ≠ i := fun h => hj (h ▸ hi)
    simp only [maskSample,hj,ite_false,Function.update_of_ne hji]

omit [Fintype I] [Fintype C] in
theorem maskSample_update_outside (A : Finset I) (a x : I → C) (i : I) (hi : i ∉ A) (c : C) :
    maskSample A a (Function.update x i c) = Function.update (maskSample A a x) i c := by
  funext j
  by_cases hji : j = i
  · subst j
    simp only [maskSample,hi,ite_false,Function.update_self]
  · simp only [maskSample,Function.update_of_ne hji]

end SingletonTransfer.WeightedKernel
