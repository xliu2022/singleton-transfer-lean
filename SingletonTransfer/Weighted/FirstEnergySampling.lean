module

public import SingletonTransfer.Weighted.FirstLevelEnergy
public import SingletonTransfer.Weighted.CoordinateSampling

/-! # Exact transport of first-level energy along product sample maps -/

@[expose] public section

namespace SingletonTransfer.WeightedKernel

open scoped BigOperators
open Reduced.Sampling

universe u v w

variable {ι : Type u} {X : ι → Type v} {Y : ι → Type w}
  [Fintype ι] [DecidableEq ι] [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]

theorem firstLevel_pushWeight_pi (σ : ∀ i, Y i → X i)
    (μ : ∀ i, Y i → ℝ) (f : (∀ i, X i) → ℝ) (i : ι) (a : Y i) :
    firstLevel (fun j => Palette.pushWeight (σ j) (μ j)) f i (σ i a) =
      firstLevel μ (fun y => f (fun j => σ j (y j))) i a := by
  unfold firstLevel
  rw [coordinateMean_pushWeight_pi, ← pushWeight_pi_map, mean_pushWeight]
  rfl

theorem firstEnergy_pushWeight_pi (σ : ∀ i, Y i → X i)
    (μ : ∀ i, Y i → ℝ) (f : (∀ i, X i) → ℝ) :
    firstEnergy (fun j => Palette.pushWeight (σ j) (μ j)) f =
      firstEnergy μ (fun y => f (fun j => σ j (y j))) := by
  unfold firstEnergy
  apply Finset.sum_congr rfl
  intro i _
  change mean (Palette.pushWeight (σ i) (μ i))
    (fun a => (firstLevel (fun j => Palette.pushWeight (σ j) (μ j)) f i a) ^ 2) = _
  rw [mean_pushWeight]
  simp only [Function.comp_apply, firstLevel_pushWeight_pi, normSq, mean]

end SingletonTransfer.WeightedKernel
