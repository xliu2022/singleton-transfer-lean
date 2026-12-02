module

public import SingletonTransfer.Palette.DirectedCliqueMarginals
public import SingletonTransfer.Weighted.UniformInjectionSampling
public import SingletonTransfer.Palette.CountsUniformProjection
public import SingletonTransfer.Weighted.SupportedCoupling

/-!
# Complete-subrelation marginals at small orders, and the omitted order bound

For T < 3 the clique condition is vacuous, but distinctness still needs
T ≤ n. Uniform injections give exactly uniform marginals in these cases.
The original unrestricted statement has a genuine n=1, T=2 counterexample;
it is recorded explicitly below, rather than silently adding a premise.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Palette

open Finset WeightedKernel Reduced.Sampling TestSystem
open scoped BigOperators

universe u
attribute [local instance] Classical.propDecidable

variable {V : Type u} [Fintype V]

theorem exists_small_complete_marginals (P : Palette 3 V)
    (T : ℕ) (hT : T < 3) (hTn : T ≤ Fintype.card V) :
    ∃ ν : (Fin T → V) → ℝ, IsProbabilityWeight ν ∧
      (∀ t, ν t ≠ 0 → Function.Injective t ∧ IsCompleteTuple P t) ∧
      ∀ j x, (∑ t, if t j = x then ν t else 0) = uniformWeight V x := by
  classical
  let instInj : Nonempty (Fin T ↪ V) := Function.Embedding.nonempty_of_card_le
    (by simpa only [Fintype.card_fin] using hTn)
  let ν := pushWeight (fun f : Fin T ↪ V => (f : Fin T → V)) (uniformWeight (Fin T ↪ V))
  refine ⟨ν, isProbabilityWeight_uniformWeight.pushWeight _, ?_, ?_⟩
  · intro t ht
    obtain ⟨f, rfl⟩ := WeightedChannel.exists_preimage_of_pushWeight_ne_zero
      (fun f : Fin T ↪ V => (f : Fin T → V)) (uniformWeight (Fin T ↪ V)) t ht
    refine ⟨f.injective, ?_⟩
    intro e
    have hc := Fintype.card_le_of_injective e e.injective
    simp only [Fintype.card_fin] at hc
    omega
  · intro j x
    have hp : pushWeight (fun t : Fin T → V => t j) ν = uniformWeight V := by
      change pushWeight (fun t : Fin T → V => t j)
        (pushWeight (fun f : Fin T ↪ V => (f : Fin T → V))
          (uniformWeight (Fin T ↪ V))) = uniformWeight V
      rw [← pushWeight_comp]
      exact pushWeight_injection_evaluation j
    have hv := congrFun hp x
    simpa only [pushWeight, sum_filter] using hv

/-- Corrected Lemma 6.11 for every target order, with the necessary
size bound made explicit. The former T ≥ 3 theorem remains unchanged. -/
theorem exists_directed_complete_marginals_bounded_order (P : Palette 3 V)
    (hR : P.Rainbow) {r : ℝ} (hr : 0 ≤ r)
    (hP : P.HasMinCodegree ((1-r)*Fintype.card V))
    (hn : 0 < Fintype.card V) (T : ℕ) (hTn : T ≤ Fintype.card V)
    (hsmall : 6*(T : ℝ)*(T.choose 3 : ℝ)*(r+1/Fintype.card V) < 1) :
    ∃ ν : (Fin T → V) → ℝ, IsProbabilityWeight ν ∧
      (∀ t, ν t ≠ 0 → Function.Injective t ∧ IsCompleteTuple P t) ∧
      ∀ j x, (∑ t, if t j = x then ν t else 0) = uniformWeight V x := by
  by_cases hT : 3 ≤ T
  · exact exists_directed_complete_marginals P hR hr hP hn T hT hsmall
  · exact exists_small_complete_marginals P T (by omega) hTn

/-- The original statement without an order restriction is false under
its distinct-input directed-codegree convention. All displayed numerical
hypotheses hold at n=1, T=2, r=1/2, while no required law exists. -/
theorem uniform_complete_marginals_missing_order_counterexample :
    (empty 3 (Fin 1)).Rainbow ∧
    (empty 3 (Fin 1)).HasMinCodegree ((1 - (1/2 : ℝ)) * 1) ∧
    6 * (2 : ℝ) * (Nat.choose 2 3 : ℝ) * ((1/2 : ℝ) + 1/1) < 1 ∧
    ¬ ∃ ν : (Fin 2 → Fin 1) → ℝ, IsProbabilityWeight ν ∧
      (∀ t, ν t ≠ 0 → Function.Injective t ∧ IsCompleteTuple (empty 3 (Fin 1)) t) ∧
      ∀ j x, (∑ t, if t j = x then ν t else 0) = uniformWeight (Fin 1) x := by
  refine ⟨rainbow_empty, ?_, by norm_num, ?_⟩
  · intro f x hx
    have hc := Fintype.card_le_of_injective x hx
    rw [card_otherPositions, Fintype.card_fin] at hc
    omega
  · rintro ⟨ν, hν, hsupport, _⟩
    have hzero (t : Fin 2 → Fin 1) : ν t = 0 := by
      by_contra ht
      have hc := Fintype.card_le_of_injective t (hsupport t ht).1
      norm_num only [Fintype.card_fin] at hc
    have hsum : (∑ t, ν t) = 0 := by simp only [hzero, sum_const_zero]
    have hnorm := hν.2
    linarith

end SingletonTransfer.Palette
