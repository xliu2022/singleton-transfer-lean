module

public import SingletonTransfer.Weighted.MixingKernel
public import SingletonTransfer.Reduced.SamplingBasic

/-! Actual mixing kernels for finite directed relations with dense rows and columns. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.WeightedKernel

open Reduced.Sampling
open scoped BigOperators

universe u
variable {X : Type u} [Fintype X]
attribute [local instance] Classical.propDecidable

theorem rowMass_allowed_eq_card (G : X → X → Prop) (x : X) :
    rowMass (uniformWeight X) (allowed G) x =
      ((Finset.univ.filter (G x)).card : ℝ)/Fintype.card X := by
  rw [Finset.card_filter,Nat.cast_sum,Finset.sum_div]
  unfold rowMass
  apply Finset.sum_congr rfl
  intro y _
  by_cases hxy : G x y <;> simp [allowed,uniformWeight,hxy]

theorem columnMass_allowed_eq_card (G : X → X → Prop) (y : X) :
    columnMass (uniformWeight X) (allowed G) y =
      ((Finset.univ.filter (fun x => G x y)).card : ℝ)/Fintype.card X := by
  rw [Finset.card_filter,Nat.cast_sum,Finset.sum_div]
  unfold columnMass
  apply Finset.sum_congr rfl
  intro x _
  by_cases hxy : G x y <;> simp [allowed,uniformWeight,hxy]

theorem exists_uniform_directed_mixingKernel [Nonempty X] (G : X → X → Prop)
    {r : ℝ} (hr : 0 < r) (hr3 : r ≤ 1/3)
    (hrow : ∀ x, (1-r)*Fintype.card X ≤ ((Finset.univ.filter (G x)).card : ℝ))
    (hcol : ∀ y, (1-r)*Fintype.card X ≤
      ((Finset.univ.filter (fun x => G x y)).card : ℝ)) :
    ∃ K : X → X → ℝ, (∀ x y, 0 ≤ K x y) ∧ Supported G K ∧
      DoublyStochastic (uniformWeight X) K ∧
      MeanZeroBound (uniformWeight X) K (3*r) := by
  have hn : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  apply exists_mixingKernel isProbabilityWeight_uniformWeight
    (fun _ => one_div_pos.mpr hn) G hr hr3
  · intro x
    have hh : 1-r ≤ rowMass (uniformWeight X) (allowed G) x := by
      rw [rowMass_allowed_eq_card]
      exact (le_div_iff₀ hn).mpr (hrow x)
    rw [rowMass_allowed G isProbabilityWeight_uniformWeight] at hh
    linarith only [hh]
  · intro y
    have hh : 1-r ≤ columnMass (uniformWeight X) (allowed G) y := by
      rw [columnMass_allowed_eq_card]
      exact (le_div_iff₀ hn).mpr (hcol y)
    rw [columnMass_allowed G isProbabilityWeight_uniformWeight] at hh
    linarith only [hh]

end SingletonTransfer.WeightedKernel
