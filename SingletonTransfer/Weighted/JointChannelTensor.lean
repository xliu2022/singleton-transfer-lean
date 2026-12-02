module

public import SingletonTransfer.Weighted.RectangularPiKernel
public import SingletonTransfer.Reduced.SamplingProducts

/-!
# Tensorization of actual finite head–tail observations

The hypotheses are exact one-coordinate joint laws. The conclusion is an
identity under the original independent row experiment, for arbitrary
functions of all heads and all tails.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.WeightedChannel

open WeightedKernel Reduced.Sampling
open scoped BigOperators

universe u v w z

section Single

variable {Ω : Type u} {X : Type v} {Y : Type w}
  [Fintype Ω] [Fintype X] [Fintype Y]

theorem joint_pushWeight_of_bilinear
    (ω : Ω → ℝ) (μ : X → ℝ) (ν : Y → ℝ) (K : Y → X → ℝ)
    (head : Ω → X) (tail : Ω → Y)
    (hjoint : ∀ (f : X → ℝ) (g : Y → ℝ),
      mean ω (fun a => f (head a) * g (tail a)) =
        mean ν (fun y => apply μ K f y * g y)) :
    Palette.pushWeight (fun a => (head a, tail a)) ω =
      fun p : X × Y => ν p.2 * μ p.1 * K p.2 p.1 := by
  classical
  funext p
  rcases p with ⟨x, y⟩
  have h := hjoint (fun z => if z = x then 1 else 0)
    (fun z => if z = y then 1 else 0)
  have h' : (∑ a, if tail a = y then if head a = x then ω a else 0 else 0) =
      ν y * (μ x * K y x) := by
    simpa [mean, apply, mul_ite, ite_mul] using h
  rw [mul_assoc, ← h']
  simp only [Palette.pushWeight, Finset.sum_filter, Prod.mk.injEq]
  apply Finset.sum_congr rfl
  intro a _
  by_cases hh : head a = x <;> by_cases ht : tail a = y <;> simp [hh, ht]

end Single

def piPairEquiv {I : Type u} (X : I → Type v) (Y : I → Type w) :
    (∀ i, X i × Y i) ≃ (∀ i, X i) × (∀ i, Y i) where
  toFun p := (fun i => (p i).1, fun i => (p i).2)
  invFun p i := (p.1 i, p.2 i)
  left_inv p := by funext i; rfl
  right_inv p := rfl

variable {I : Type u} {Ω : I → Type v} {X : I → Type w} {Y : I → Type z}
  [Fintype I] [DecidableEq I] [∀ i, Fintype (Ω i)]
  [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]

theorem mean_product_head_tail_of_joint
    (ω : ∀ i, Ω i → ℝ) (μ : ∀ i, X i → ℝ) (ν : ∀ i, Y i → ℝ)
    (K : ∀ i, Y i → X i → ℝ)
    (head : ∀ i, Ω i → X i) (tail : ∀ i, Ω i → Y i)
    (hjoint : ∀ i (f : X i → ℝ) (g : Y i → ℝ),
      mean (ω i) (fun a => f (head i a) * g (tail i a)) =
        mean (ν i) (fun y => apply (μ i) (K i) f y * g y))
    (F : (∀ i, X i) → ℝ) (G : (∀ i, Y i) → ℝ) :
    mean (piWeight ω) (fun a => F (fun i => head i (a i)) * G (fun i => tail i (a i))) =
      mean (piWeight ν) (fun y => apply (piWeight μ) (piKernel K) F y * G y) := by
  let joint : ∀ i, (X i × Y i) → ℝ := fun i p => ν i p.2 * μ i p.1 * K i p.2 p.1
  have hp : (fun i => Palette.pushWeight (fun a => (head i a, tail i a)) (ω i)) = joint := by
    funext i
    exact joint_pushWeight_of_bilinear (ω i) (μ i) (ν i) (K i) (head i) (tail i) (hjoint i)
  have hpush : mean (piWeight ω)
      (fun a => F (fun i => head i (a i)) * G (fun i => tail i (a i))) =
      mean (piWeight joint) (fun p => F (fun i => (p i).1) * G (fun i => (p i).2)) := by
    rw [← hp, ← pushWeight_pi_map, mean_pushWeight]
    rfl
  rw [hpush]
  have hsum : mean (piWeight joint) (fun p => F (fun i => (p i).1) * G (fun i => (p i).2)) =
      ∑ p : (∀ i, X i) × (∀ i, Y i),
        (piWeight ν p.2 * piWeight μ p.1 * piKernel K p.2 p.1) * (F p.1 * G p.2) := by
    apply Fintype.sum_equiv (piPairEquiv X Y)
    intro p
    simp only [piWeight, joint, piKernel, Finset.prod_mul_distrib, piPairEquiv]
    rfl
  rw [hsum, Fintype.sum_prod_type_right]
  apply Finset.sum_congr rfl
  intro y _
  simp only [apply, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  ring

end SingletonTransfer.WeightedChannel
