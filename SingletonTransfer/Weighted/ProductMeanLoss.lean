module

public import SingletonTransfer.Weighted.UniformRestriction

/-! # Additive expectation loss under independent coordinate law changes -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.WeightedKernel

open scoped BigOperators
open Reduced.Sampling

universe u v

variable {I : Type u} {X : I → Type v} [Fintype I] [DecidableEq I]
  [∀ i, Fintype (X i)]

theorem mean_pi_le_of_unit_tests (μ ν : ∀ i, X i → ℝ)
    (hμ : ∀ i, Palette.IsProbabilityWeight (μ i))
    (hν : ∀ i, Palette.IsProbabilityWeight (ν i)) (δ : I → ℝ)
    (hloss : ∀ i (g : X i → ℝ), (∀ x, g x ∈ Set.Icc (0 : ℝ) 1) →
      mean (μ i) g ≤ mean (ν i) g + δ i)
    (f : (∀ i, X i) → ℝ) (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) :
    mean (piWeight μ) f ≤ mean (piWeight ν) f + ∑ i, δ i := by
  classical
  let laws (S : Finset I) : ∀ i, X i → ℝ := fun i => if i ∈ S then ν i else μ i
  have hprob (S : Finset I) (i : I) : Palette.IsProbabilityWeight (laws S i) := by
    unfold laws
    split_ifs
    · exact hν i
    · exact hμ i
  have hind (S : Finset I) :
      mean (piWeight μ) f ≤ mean (piWeight (laws S)) f + ∑ i ∈ S, δ i := by
    induction S using Finset.induction_on with
    | empty => simp only [laws, Finset.notMem_empty, ite_false, Finset.sum_empty, add_zero, le_refl]
    | @insert i S hi ih =>
      have hc := hloss i (coordinateMean (laws S) f i)
        (fun a => coordinateMean_mem_Icc (hprob S) hf i a)
      have hold : laws S i = μ i := by simp only [laws, hi, ite_false]
      have hnew : laws (insert i S) = Function.update (laws S) i (ν i) := by
        funext j
        by_cases hji : j = i
        · subst j
          simp only [laws, Finset.mem_insert_self, ite_true, Function.update_self]
        · simp only [laws, Finset.mem_insert, hji, false_or, Function.update_of_ne hji]
      have hm : mean (μ i) (coordinateMean (laws S) f i) = mean (piWeight (laws S)) f := by
        rw [← hold, mean_coordinateMean (hprob S)]
      have hn : mean (ν i) (coordinateMean (laws S) f i) =
          mean (piWeight (laws (insert i S))) f := by
        rw [hnew, mean_pi_update (hprob S)]
      rw [hm, hn] at hc
      rw [Finset.sum_insert hi]
      linarith only [ih, hc]
  have h := hind Finset.univ
  have he : laws Finset.univ = ν := by
    funext i
    simp only [laws, Finset.mem_univ, ite_true]
  rwa [he] at h

end SingletonTransfer.WeightedKernel
