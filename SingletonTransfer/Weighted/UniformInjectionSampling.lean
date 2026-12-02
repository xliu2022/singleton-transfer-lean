module

public import SingletonTransfer.Reduced.SamplingBasic
public import SingletonTransfer.Weighted.AlignedSampling
public import Mathlib.Data.Fintype.CardEmbedding

/-!
# Exact single-position marginals of actual uniform injections

The sample space consists of the finite type of embeddings. Permuting the
target shows that every value has the same fiber weight; normalization then
gives the uniform marginal. No probabilistic representation is assumed.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.WeightedKernel

open scoped BigOperators
open Reduced.Sampling

universe u v

variable {J : Type u} {X : Type v} [Fintype J] [Fintype X]
  [DecidableEq X]

theorem pushWeight_injection_evaluation [Nonempty (J ↪ X)] (j : J) :
    Palette.pushWeight (fun a : J ↪ X => a j) (uniformWeight (J ↪ X)) =
      uniformWeight X := by
  classical
  let : Nonempty X := ⟨(Classical.choice ‹Nonempty (J ↪ X)›) j⟩
  let p : X → ℝ := Palette.pushWeight (fun a : J ↪ X => a j) (uniformWeight (J ↪ X))
  have hp (x y : X) : p x = p y := by
    let e : (J ↪ X) ≃ (J ↪ X) :=
      Equiv.embeddingCongr (Equiv.refl J) (Equiv.swap x y)
    dsimp only [p, Palette.pushWeight]
    simp only [Finset.sum_filter]
    apply Fintype.sum_equiv e
    intro a
    have heval : e a j = Equiv.swap x y (a j) := rfl
    have he : e a j = y ↔ a j = x := by
      rw [heval]
      constructor
      · intro h
        have hh := congrArg (Equiv.swap x y) h
        simpa using hh
      · intro h
        simp [h]
    simp only [he, uniformWeight]
    by_cases h : a j = x <;> simp [h]
  have hprob : Palette.IsProbabilityWeight p :=
    isProbabilityWeight_uniformWeight.pushWeight _
  funext x
  change p x = 1 / (Fintype.card X : ℝ)
  apply (eq_div_iff (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)).2
  have hs : (∑ y, p y) = (Fintype.card X : ℝ) * p x := by
    have he (y : X) : p y = p x := hp y x
    simp_rw [he]
    simp
  linarith [hprob.2]

theorem mean_injection_evaluation [Nonempty (J ↪ X)] (j : J) (f : X → ℝ) :
    mean (uniformWeight (J ↪ X)) (fun a => f (a j)) = mean (uniformWeight X) f := by
  have h := mean_pushWeight (fun a : J ↪ X => a j) (uniformWeight (J ↪ X)) f
  rw [pushWeight_injection_evaluation j] at h
  exact h.symm

theorem normSq_injection_evaluation [Nonempty (J ↪ X)] (j : J) (f : X → ℝ) :
    normSq (uniformWeight (J ↪ X)) (fun a => f (a j)) = normSq (uniformWeight X) f :=
  mean_injection_evaluation j (fun x => (f x) ^ 2)

end SingletonTransfer.WeightedKernel
