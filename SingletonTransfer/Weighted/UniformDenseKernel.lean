module

public import SingletonTransfer.Weighted.MixingKernel
public import SingletonTransfer.Weighted.TothDenseProduct
public import SingletonTransfer.Reduced.SamplingBasic

/-! # Actual stationary mixing kernels from ordinary minimum degree -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.GraphExpansion

open scoped BigOperators
open WeightedKernel Reduced.Sampling

universe u

variable {X : Type u} [Fintype X]

theorem rowMass_allowed_eq_degree (G : X → X → Prop) (hG : Std.Symm G) (x : X) :
    rowMass (uniformWeight X) (allowed G) x =
      ((neighbors G {x}).card : ℝ) / Fintype.card X := by
  classical
  have hn : neighbors G {x} = Finset.univ.filter (fun y => G x y) := by
    ext y
    simp only [mem_neighbors, Finset.mem_singleton, exists_eq_left, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact ⟨hG.symm y x, hG.symm x y⟩
  rw [hn, Finset.card_filter, Nat.cast_sum, Finset.sum_div]
  unfold rowMass
  apply Finset.sum_congr rfl
  intro y _
  by_cases hxy : G x y <;> simp [allowed, uniformWeight, hxy]

theorem rowMass_missing_le_of_degree [Nonempty X] (G : X → X → Prop) (hG : Std.Symm G)
    {r : ℝ} (hdeg : ∀ x, (1 - r) * Fintype.card X ≤ ((neighbors G {x}).card : ℝ)) (x : X) :
    rowMass (uniformWeight X) (missing G) x ≤ r := by
  have hn : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have hrow : 1 - r ≤ rowMass (uniformWeight X) (allowed G) x := by
    rw [rowMass_allowed_eq_degree G hG x]
    exact (le_div_iff₀ hn).2 (hdeg x)
  rw [rowMass_allowed G isProbabilityWeight_uniformWeight] at hrow
  linarith

theorem exists_uniform_mixingKernel [Nonempty X] (G : X → X → Prop) (hG : Std.Symm G)
    {r : ℝ} (hr : 0 < r) (hr3 : r ≤ 1 / 3)
    (hdeg : ∀ x, (1 - r) * Fintype.card X ≤ ((neighbors G {x}).card : ℝ)) :
    ∃ K : X → X → ℝ, (∀ x y, 0 ≤ K x y) ∧ Supported G K ∧
      DoublyStochastic (uniformWeight X) K ∧
      MeanZeroBound (uniformWeight X) K (3 * r) := by
  obtain ⟨K, hpos, hsupp, hstat, hbound, _⟩ := exists_symmetric_mixingKernel
    isProbabilityWeight_uniformWeight (fun _ => one_div_pos.mpr (by exact_mod_cast Fintype.card_pos))
    G hG hr hr3 (rowMass_missing_le_of_degree G hG hdeg)
  exact ⟨K, hpos, hsupp, hstat, hbound⟩

end SingletonTransfer.GraphExpansion
