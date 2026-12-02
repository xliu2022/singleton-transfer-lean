module

public import SingletonTransfer.Weighted.InjectionChannel
public import SingletonTransfer.Weighted.UniformSigmaSampling
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Exact disintegration of uniform injections

An injection on `m+1` labelled positions is an injection on its last `m`
positions and a uniformly chosen vertex outside its image. This is an actual
equivalence of finite sample spaces with constant fiber cardinalities.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.InjectionChannel

open scoped BigOperators
open WeightedKernel Reduced.Sampling

universe u

variable {X : Type u} [Fintype X] [DecidableEq X] {m : ℕ}

theorem mem_remaining_iff {J : Type*} [Fintype J] (a : J ↪ X) (x : X) :
    x ∈ remaining a ↔ x ∉ Set.range (a : J → X) := by
  simp [remaining, used, Set.mem_range]

def remainingEquiv {J : Type*} [Fintype J] (a : J ↪ X) :
    { x // x ∉ Set.range (a : J → X) } ≃ remaining a :=
  Equiv.subtypeEquivRight fun x => (mem_remaining_iff a x).symm

def splitEquiv : (Fin (m + 1) ↪ X) ≃ (Σ a : Fin m ↪ X, remaining a) :=
  (Equiv.embeddingFinSucc m X).trans (Equiv.sigmaCongrRight remainingEquiv)

def consEmbedding (a : Fin m ↪ X) (x : remaining a) : Fin (m + 1) ↪ X :=
  splitEquiv.symm ⟨a, x⟩

@[simp] theorem consEmbedding_zero (a : Fin m ↪ X) (x : remaining a) :
    consEmbedding a x 0 = x.val := rfl

@[simp] theorem consEmbedding_succ (a : Fin m ↪ X) (x : remaining a) (j : Fin m) :
    consEmbedding a x j.succ = a j := rfl

@[simp] theorem splitEquiv_fst (a : Fin (m + 1) ↪ X) (j : Fin m) :
    (splitEquiv a).1 j = a j.succ := rfl

@[simp] theorem splitEquiv_snd (a : Fin (m + 1) ↪ X) :
    (splitEquiv a).2.val = a 0 := rfl

theorem mean_uniform_injection_succ (f : (Fin (m + 1) ↪ X) → ℝ) :
    mean (uniformWeight (Fin (m + 1) ↪ X)) f =
      mean (uniformWeight (Fin m ↪ X))
        (fun a => mean (uniformWeight (remaining a)) (fun x => f (consEmbedding a x))) := by
  have hc (a : Fin m ↪ X) : Fintype.card (remaining a) = Fintype.card X - m := by
    simp only [Fintype.card_coe, card_remaining, Fintype.card_fin]
  calc
    _ = mean (uniformWeight (Σ a : Fin m ↪ X, remaining a))
        (fun p => f (splitEquiv.symm p)) :=
      (mean_uniform_equiv splitEquiv.symm f).symm
    _ = _ := mean_uniform_sigma_of_card hc _

theorem outsideMean_eq_mean_remaining {J : Type*} [Fintype J]
    (hm : Fintype.card J < Fintype.card X) (f : X → ℝ) (a : J ↪ X) :
    outsideMean f a = mean (uniformWeight (remaining a)) (fun x => f x.val) := by
  rw [← average_eq_mean]
  simp only [outsideMean, average, Fintype.card_coe, card_remaining, Nat.cast_sub hm.le,
    Finset.sum_coe_sort, denominator]

/-- The joint mean of a new vertex and an arbitrary function of the anchors
is exactly the channel correlation under the original injection law. -/
theorem mean_head_times_tail (hm : m < Fintype.card X)
    (f : X → ℝ) (g : (Fin m ↪ X) → ℝ) :
    mean (uniformWeight (Fin (m + 1) ↪ X))
      (fun a => f (a 0) * g (splitEquiv a).1) =
      mean (uniformWeight (Fin m ↪ X)) (fun a => outsideMean f a * g a) := by
  rw [mean_uniform_injection_succ]
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  have he (x : remaining a) : splitEquiv (consEmbedding a x) = ⟨a, x⟩ :=
    splitEquiv.apply_symm_apply ⟨a, x⟩
  simp only [consEmbedding_zero, he]
  rw [mean_mul_const, outsideMean_eq_mean_remaining (by simpa using hm)]

end SingletonTransfer.InjectionChannel
