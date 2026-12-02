module

public import SingletonTransfer.Palette.ProfileCompletion
public import SingletonTransfer.Weighted.BlockMixtures
public import SingletonTransfer.Reduced.SamplingProducts

/-! Independent profile coordinates have the exact expected diagonal relation law. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Palette

open WeightedKernel Reduced.Sampling

universe u
attribute [local instance] Classical.propDecidable
variable {k : ℕ} {A : Type u} [Fintype A]

theorem pushWeight_pi_evaluation {ν : Fin k → A → ℝ}
    (hν : ∀ i, IsProbabilityWeight (ν i)) (i : Fin k) :
    pushWeight (fun θ : Fin k → A => θ i) (piWeight ν) = ν i := by
  classical
  funext a
  rw [pushWeight_apply_eq_mean]
  rw [mean_coordinate_lift hν i (fun b => if b = a then (1 : ℝ) else 0)]
  simp [mean]

theorem mean_profilePalette_indicator (R : Palette k A)
    {ν : Fin k → Fin k → A → ℝ} (hν : ∀ i j, IsProbabilityWeight (ν i j)) :
    mean (piWeight (fun i => piWeight (ν i))) (indicator (profilePalette R).tuples) =
      mean (piWeight (fun i => ν i i)) (indicator R.tuples) := by
  classical
  have he : indicator (profilePalette R).tuples =
      fun θ => indicator R.tuples (fun i => θ i i) := by
    funext θ
    simp only [indicator, mem_profilePalette]
    split_ifs <;> rfl
  rw [he]
  have hw : pushWeight (fun θ : Fin k → Fin k → A => fun i => θ i i)
      (piWeight (fun i => piWeight (ν i))) = piWeight (fun i => ν i i) := by
    rw [pushWeight_pi_map (fun i (θ : Fin k → A) => θ i)]
    apply congrArg piWeight
    funext i
    exact pushWeight_pi_evaluation (hν i) i
  rw [← hw, mean_pushWeight]
  rfl

end SingletonTransfer.Palette
