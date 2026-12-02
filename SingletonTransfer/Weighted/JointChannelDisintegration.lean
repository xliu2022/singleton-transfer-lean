module

public import SingletonTransfer.Weighted.JointChannelTensor

/-! # Exact conditional means for functions depending jointly on heads and tails -/

@[expose] public section

namespace SingletonTransfer.WeightedChannel

open WeightedKernel

universe u v w

variable {Ω : Type u} {X : Type v} {Y : Type w}
  [Fintype Ω] [Fintype X] [Fintype Y]

theorem mean_head_tail_function_of_joint
    (ω : Ω → ℝ) (μ : X → ℝ) (ν : Y → ℝ) (K : Y → X → ℝ)
    (head : Ω → X) (tail : Ω → Y)
    (hjoint : ∀ (f : X → ℝ) (g : Y → ℝ),
      mean ω (fun a => f (head a) * g (tail a)) =
        mean ν (fun y => apply μ K f y * g y)) (F : Y → X → ℝ) :
    mean ω (fun a => F (tail a) (head a)) = mean ν (fun y => apply μ K (F y) y) := by
  have hpush := joint_pushWeight_of_bilinear ω μ ν K head tail hjoint
  calc
    _ = mean (Palette.pushWeight (fun a => (head a, tail a)) ω)
        (fun p => F p.2 p.1) := (mean_pushWeight _ _ _).symm
    _ = mean (fun p : X × Y => ν p.2 * μ p.1 * K p.2 p.1)
        (fun p => F p.2 p.1) := by rw [hpush]
    _ = _ := by
      simp only [mean, Fintype.sum_prod_type_right, apply, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro x _
      ring

end SingletonTransfer.WeightedChannel
