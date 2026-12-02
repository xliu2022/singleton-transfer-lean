module

public import SingletonTransfer.Weighted.TensorHeadDecomposition

/-! # Actual coordinate means under head/tail decomposition -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.TensorDerivative

open scoped BigOperators
open WeightedKernel

universe u

variable {X : Type u} [Fintype X]

theorem coordinateMean_headMean (μ : X → ℝ) {t : ℕ}
    (f : (Fin (t + 1) → X) → ℝ) (i : Fin t) (a : X) :
    coordinateMean (fun _ : Fin t => μ) (headMean μ f) i a =
      coordinateMean (fun _ : Fin (t + 1) => μ) f i.succ a := by
  unfold coordinateMean headMean
  rw [mean_pi_fin_succ]
  simp_rw [← Fin.cons_update]
  exact mean_swap _ _ _

theorem coordinateMean_zero {μ : X → ℝ} (hμ : Palette.IsProbabilityWeight μ)
    {t : ℕ} (f : (Fin (t + 1) → X) → ℝ) (a : X) :
    coordinateMean (fun _ : Fin (t + 1) => μ) f 0 a =
      mean (piWeight (fun _ : Fin t => μ)) (fun z => f (Fin.cons a z)) := by
  unfold coordinateMean
  rw [mean_pi_fin_succ]
  simp only [Fin.update_cons_zero]
  exact mean_const hμ _

theorem mean_headRemainder {μ : X → ℝ} (hμ : Palette.IsProbabilityWeight μ)
    {t : ℕ} (f : (Fin (t + 1) → X) → ℝ) (x : X) :
    mean (piWeight (fun _ : Fin t => μ)) (headRemainder μ f x) =
      firstLevel (fun _ : Fin (t + 1) => μ) f 0 x := by
  unfold headRemainder firstLevel
  rw [mean_sub, mean_headMean, coordinateMean_zero hμ]

theorem energy_zero {Y : Type*} [Fintype Y] (μ : X → ℝ) (ν : Y → ℝ)
    (K : Y → X → ℝ) (f : (Fin 0 → X) → ℝ) : energy μ ν K f = 0 := by
  unfold energy normSq
  change (∑ d : PEmpty, _) = 0
  exact Finset.sum_eq_zero (fun d _ => PEmpty.elim d)

end SingletonTransfer.TensorDerivative
