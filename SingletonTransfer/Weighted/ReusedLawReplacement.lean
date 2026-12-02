module

public import SingletonTransfer.Weighted.FreshObservationCount

/-! Actual bounded constraint products change by at most the sum of coordinate law distances. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.WeightedKernel

open scoped BigOperators

universe u v w
variable {J : Type u} {E : Type v} {A : Type w} {k : ℕ}
  [Fintype J] [DecidableEq J] [Fintype E] [Fintype A]

theorem abs_reusedObservationCount_sub_le (s : E → (Fin k ↪ J))
    {R : E → (Fin k → A) → ℝ}
    (hR : ∀ e x, R e x ∈ Set.Icc (0 : ℝ) 1)
    {μ ν : J → A → ℝ}
    (hμ : ∀ j, Palette.IsProbabilityWeight (μ j))
    (hν : ∀ j, Palette.IsProbabilityWeight (ν j)) :
    |reusedObservationCount s R μ - reusedObservationCount s R ν| ≤
      ∑ j, lawDistance (μ j) (ν j) := by
  apply (abs_mean_sub_le_lawDistance _ _ _ ?_).trans (lawDistance_pi_le hμ hν)
  intro x
  have h0 : 0 ≤ ∏ e, R e (fun i => x (s e i)) :=
    Finset.prod_nonneg fun e _ => (hR e _).1
  rw [abs_of_nonneg h0]
  exact Finset.prod_le_one₀ (fun e _ => (hR e _).1) (fun e _ => (hR e _).2)

end SingletonTransfer.WeightedKernel
