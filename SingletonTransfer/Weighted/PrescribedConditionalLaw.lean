module

public import SingletonTransfer.Weighted.PrescribedRetainedAssembly
public import SingletonTransfer.Weighted.PrescribedRetainedChannel
public import SingletonTransfer.Weighted.JointChannelDisintegration

/-! # The actual conditional law after revealing the retained positions -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.PrescribedInjection

open Finset WeightedKernel Reduced.Sampling

universe u v

attribute [local instance] Classical.propDecidable

variable {P : Type u} {X : Type v} [Fintype P] [Fintype X]
  [DecidableEq P] [DecidableEq X] {S : Finset P}

theorem mean_unusedRetained (a : S ↪ X) (R : Finset P)
    (b : Fin (retainedCount S R) ↪ FreeVal a) (f : X → ℝ) :
    mean (uniformWeight (FreeVal (assembleRetained a R b))) (fun x => f x.val) =
      mean (uniformWeight (InjectionChannel.remaining b)) (fun x => f x.val.val) :=
  mean_uniform_equiv (remainingRetainedEquiv a R b) (fun x => f x.val.val)

def conditionalLaw (a : S ↪ X) (p : P) (R : Finset P)
    (b : Fin (retainedCount S R) ↪ FreeVal a) : X → ℝ :=
  if hp : p ∈ S then pointWeight (a ⟨p, hp⟩)
  else Palette.pushWeight
    (Subtype.val : FreeVal (assembleRetained a R b) → X)
    (uniformWeight (FreeVal (assembleRetained a R b)))

theorem apply_retainedKernel_eq_conditionalMean (a : S ↪ X)
    (hPX : Fintype.card P ≤ Fintype.card X) (p : P) (R : Finset P) (hpR : p ∉ R)
    (f : X → ℝ) (b : Fin (retainedCount S R) ↪ FreeVal a) :
    WeightedChannel.apply (marginal a p) (retainedKernel a p R) f b =
      mean (conditionalLaw a p R b) f := by
  by_cases hp : p ∈ S
  · rw [retainedKernel, ite_eq_left hp, marginal_fixed a hPX ⟨p, hp⟩,
      conditionalLaw, dite_eq_left hp]
    simp only [WeightedChannel.apply, mul_one, mean]
  · rw [retainedKernel, ite_eq_right hp, marginal_free a hPX ⟨p, hp⟩,
      conditionalLaw, dite_eq_right hp, mean_pushWeight]
    have hm : Fintype.card (Fin (retainedCount S R)) < Fintype.card (FreeVal a) := by
      simpa only [Fintype.card_fin] using retained_head_room a hPX ⟨p, hp⟩ R hpR
    calc
      _ = WeightedChannel.apply (uniformWeight (FreeVal a)) InjectionChannel.kernel
          (fun x => f x.val) b :=
        WeightedChannel.apply_sourceEmbeddingKernel (freeValEmbedding a) _ _ f b
      _ = InjectionChannel.outsideMean (fun x => f x.val) b :=
        InjectionChannel.apply_eq_outsideMean hm _ b
      _ = mean (uniformWeight (InjectionChannel.remaining b)) (fun x => f x.val.val) :=
        InjectionChannel.outsideMean_eq_mean_remaining hm _ b
      _ = _ := (mean_unusedRetained a R b f).symm

theorem retainedKernel_row (a : S ↪ X) (hPX : Fintype.card P ≤ Fintype.card X)
    (p : P) (R : Finset P) (hpR : p ∉ R)
    (b : Fin (retainedCount S R) ↪ FreeVal a) (x : X) :
    marginal a p x * retainedKernel a p R b x = conditionalLaw a p R b x := by
  have h := apply_retainedKernel_eq_conditionalMean a hPX p R hpR
    (fun y => if y = x then 1 else 0) b
  simpa [WeightedChannel.apply, mean] using h

theorem conditionalLaw_probability (a : S ↪ X) (hPX : Fintype.card P ≤ Fintype.card X)
    (p : P) (R : Finset P) (hpR : p ∉ R)
    (b : Fin (retainedCount S R) ↪ FreeVal a) :
    Palette.IsProbabilityWeight (conditionalLaw a p R b) := by
  constructor
  · intro x
    rw [← retainedKernel_row a hPX p R hpR b x]
    exact mul_nonneg ((marginal_probability a hPX p).1 x)
      (retainedKernel_nonneg a hPX p R hpR b x)
  · have h := (retainedKernel_stationary a hPX p R hpR).1 b
    simpa only [WeightedChannel.rowMass, retainedKernel_row a hPX p R hpR] using h

theorem mean_completion_conditional (a : S ↪ X)
    (hPX : Fintype.card P ≤ Fintype.card X) (p : P) (R : Finset P) (hpR : p ∉ R)
    (F : (Fin (retainedCount S R) ↪ FreeVal a) → X → ℝ) :
    mean (uniformWeight (Completions a)) (fun e => F (retained a R e) (e.val p)) =
      mean (uniformWeight (Fin (retainedCount S R) ↪ FreeVal a))
        (fun b => mean (conditionalLaw a p R b) (F b)) := by
  have h := WeightedChannel.mean_head_tail_function_of_joint
    (uniformWeight (Completions a)) (marginal a p)
    (uniformWeight (Fin (retainedCount S R) ↪ FreeVal a)) (retainedKernel a p R)
    (fun e => e.val p) (retained a R) (retainedKernel_joint a hPX p R hpR) F
  simpa only [apply_retainedKernel_eq_conditionalMean a hPX p R hpR] using h

end SingletonTransfer.PrescribedInjection
