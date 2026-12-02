module

public import SingletonTransfer.Weighted.FirstLevelEnergy
public import SingletonTransfer.Weighted.TensorHeadCoordinates

/-! # Head/tail recursion for actual first-level energy -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.WeightedKernel

open scoped BigOperators

universe u

variable {X : Type u} [Fintype X]

omit [Fintype X] in
theorem piWeight_fin_cons {t : ℕ} (μ : Fin (t + 1) → X → ℝ) (x : X) (z : Fin t → X) :
    piWeight μ (Fin.cons x z) = μ 0 x * piWeight (fun i : Fin t => μ i.succ) z := by
  simp only [piWeight, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]

theorem mean_pi_fin_succ_varying {t : ℕ} (μ : Fin (t + 1) → X → ℝ)
    (f : (Fin (t + 1) → X) → ℝ) :
    mean (piWeight μ) f = mean (μ 0) (fun x =>
      mean (piWeight (fun i : Fin t => μ i.succ)) (fun z => f (Fin.cons x z))) := by
  unfold mean
  rw [sum_pi_fin_succ]
  simp only [piWeight_fin_cons, Finset.mul_sum, mul_assoc]

theorem coordinateMean_fin_zero {t : ℕ} {μ : Fin (t + 1) → X → ℝ}
    (hμ : Palette.IsProbabilityWeight (μ 0)) (f : (Fin (t + 1) → X) → ℝ) (a : X) :
    coordinateMean μ f 0 a =
      mean (piWeight (fun i : Fin t => μ i.succ)) (fun z => f (Fin.cons a z)) := by
  unfold coordinateMean
  rw [mean_pi_fin_succ_varying]
  simp only [Fin.update_cons_zero]
  exact mean_const hμ _

theorem coordinateMean_fin_headMean {t : ℕ} (μ : Fin (t + 1) → X → ℝ)
    (f : (Fin (t + 1) → X) → ℝ) (i : Fin t) (a : X) :
    coordinateMean (fun j : Fin t => μ j.succ) (TensorDerivative.headMean (μ 0) f) i a =
      coordinateMean μ f i.succ a := by
  unfold coordinateMean TensorDerivative.headMean
  rw [mean_pi_fin_succ_varying]
  simp_rw [← Fin.cons_update]
  exact mean_swap _ _ _

theorem mean_fin_headMean {t : ℕ} (μ : Fin (t + 1) → X → ℝ)
    (f : (Fin (t + 1) → X) → ℝ) :
    mean (piWeight (fun i : Fin t => μ i.succ)) (TensorDerivative.headMean (μ 0) f) =
      mean (piWeight μ) f := by
  rw [mean_pi_fin_succ_varying]
  exact mean_swap _ _ _

theorem firstLevel_fin_succ {t : ℕ} (μ : Fin (t + 1) → X → ℝ)
    (f : (Fin (t + 1) → X) → ℝ) (i : Fin t) (a : X) :
    firstLevel μ f i.succ a =
      firstLevel (fun j : Fin t => μ j.succ) (TensorDerivative.headMean (μ 0) f) i a := by
  unfold firstLevel
  rw [coordinateMean_fin_headMean, mean_fin_headMean]

theorem firstEnergy_fin_succ {t : ℕ} (μ : Fin (t + 1) → X → ℝ)
    (f : (Fin (t + 1) → X) → ℝ) :
    firstEnergy μ f = normSq (μ 0) (firstLevel μ f 0) +
      firstEnergy (fun i : Fin t => μ i.succ) (TensorDerivative.headMean (μ 0) f) := by
  unfold firstEnergy
  rw [Fin.sum_univ_succ]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  funext a
  exact firstLevel_fin_succ μ f i a

theorem firstEnergy_fin_zero (μ : Fin 0 → X → ℝ) (f : (Fin 0 → X) → ℝ) :
    firstEnergy μ f = 0 := by
  unfold firstEnergy
  exact Finset.sum_eq_zero (fun i _ => Fin.elim0 i)

end SingletonTransfer.WeightedKernel
