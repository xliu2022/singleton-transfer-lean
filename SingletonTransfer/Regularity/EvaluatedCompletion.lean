module

public import SingletonTransfer.Regularity.ProductEvaluationModel
public import SingletonTransfer.Palette.CompletionDegree
public import SingletonTransfer.Palette.CoordinateDegreePushforward
public import SingletonTransfer.Palette.CoordinateDegreeWeights

/-!
# Completion lines of an actual evaluation model

Positive marginal letters have actual preimages in their pair classes.
Thus the all-input completion inequality transfers to the evaluation
alphabet on every such prescribed input, including non-surjective maps.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Regularity

open WeightedKernel TestSystem

universe u v
attribute [local instance] Classical.propDecidable

variable {k : ℕ} {A : Type u} {X : Fin k → Type v}
  [Fintype A] [∀ i, Fintype (X i)]

theorem evaluated_completion_ge
    (R : Palette k A) (e : ∀ i, X i → A)
    {μ : ∀ i, X i → ℝ} (hμ : ∀ i, Palette.IsProbabilityWeight (μ i))
    {d : ℝ}
    (hdegree : TensorCompletionAtLeast μ
      (fun x => indicator R.tuples (fun i => e i (x i))) d)
    (f : Fin k) (a : OtherPositions f → A)
    (ha : ∀ i, 0 < Palette.pushWeight (e i.val) (μ i.val) (a i)) :
    d ≤ mean (Palette.pushWeight (e f) (μ f))
      (fun b => indicator R.tuples (completeTuple f a b)) := by
  classical
  have hex (i : OtherPositions f) : ∃ x : X i.val, e i.val x = a i := by
    obtain ⟨x, hx, _⟩ := Palette.exists_positive_preimage_of_pushWeight_pos
      (e i.val) (hμ i.val).1 (ha i)
    exact ⟨x, hx⟩
  choose z hz using hex
  obtain ⟨v, _⟩ := (hμ f).exists_pos
  let x : ∀ i, X i := (Equiv.piSplitAt f X).symm (v, z)
  have he (b : X f) : (fun i => e i (Function.update x f b i)) =
      completeTuple f a (e f b) := by
    funext i
    by_cases hi : i = f
    · subst i
      simp only [Function.update_self, completeTuple_free]
    · rw [Function.update_of_ne hi]
      have hx : x i = z ⟨i, hi⟩ := by
        simp only [x, Equiv.piSplitAt_symm_apply, hi, dite_false]
      rw [hx]
      exact (hz ⟨i, hi⟩).trans (completeTuple_other f a (e f b) ⟨i, hi⟩).symm
  rw [mean_pushWeight]
  apply (hdegree f x).trans_eq
  apply congrArg (mean (μ f))
  funext b
  dsimp only [Function.comp_apply]
  rw [he b]

end SingletonTransfer.Regularity
