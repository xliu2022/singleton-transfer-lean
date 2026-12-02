module

public import SingletonTransfer.Regularity.TypedResampledTensor

/-!
# Product-cell averaging preserves every completion degree

Each actual coordinate cell is resampled independently. Averaging the free
coordinate over its original law cancels its conditional resampling exactly.
The other coordinates remain probability averages of genuine original
completion lines. Thresholding then loses at most the threshold value.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Regularity

open WeightedKernel
open scoped BigOperators

universe u v
attribute [local instance] Classical.propDecidable

variable {J : Type u} {X : J → Type v} [Fintype J] [DecidableEq J]
  [∀ i, Fintype (X i)]

/-- Every actual pair of prescribed inputs has the stated completion weight. -/
def TensorCompletionAtLeast (μ : ∀ i, X i → ℝ) (f : (∀ i, X i) → ℝ) (d : ℝ) : Prop :=
  ∀ i (x : ∀ j, X j), d ≤ mean (μ i) (fun v => f (Function.update x i v))

theorem mean_pi_update_law (μ : ∀ i, X i → ℝ) (i : J) (ν : X i → ℝ)
    (f : (∀ j, X j) → ℝ) :
    mean (piWeight (Function.update μ i ν)) f =
      mean ν (fun a => mean (piWeight (fun j : {j // j ≠ i} => μ j.val))
        (fun z => f ((Equiv.piSplitAt i X).symm (a, z)))) := by
  rw [mean_pi_split _ _ i]
  simp only [Function.update_self]
  congr 1
  funext a
  have hother : (fun j : {j // j ≠ i} => Function.update μ i ν j.val) =
      (fun j : {j // j ≠ i} => μ j.val) := by
    funext j
    exact Function.update_of_ne j.property _ _
  rw [hother]

namespace TypedProductPartition

theorem resampledStep_update (P : TypedProductPartition J X)
    (μ : ∀ i, X i → ℝ) (f : (∀ i, X i) → ℝ)
    (i : J) (x : ∀ j, X j) (v : X i) :
    P.resampledStep μ f (Function.update x i v) =
      mean (resampleWeight (μ i) (P i).label ((P i).label v))
        (fun a => mean (piWeight (fun j : {j // j ≠ i} =>
          resampleWeight (μ j.val) (P j.val).label ((P j.val).label (x j.val))))
            (fun z => f ((Equiv.piSplitAt i X).symm (a, z)))) := by
  let ν : ∀ j, X j → ℝ := fun j =>
    resampleWeight (μ j) (P j).label ((P j).label (x j))
  have hweights : (fun j => resampleWeight (μ j) (P j).label
      ((P j).label (Function.update x i v j))) =
        Function.update ν i (resampleWeight (μ i) (P i).label ((P i).label v)) := by
    funext j
    by_cases hj : j = i
    · subst j
      simp only [Function.update_self]
    · simp only [Function.update_of_ne hj, ν]
  change mean (piWeight (fun j => resampleWeight (μ j) (P j).label
    ((P j).label (Function.update x i v j)))) f = _
  rw [hweights, mean_pi_update_law]

/-- The averaged free-coordinate cell law is exactly the original law. -/
theorem mean_resampledStep_line (P : TypedProductPartition J X)
    {μ : ∀ i, X i → ℝ} (hμ : ∀ i, Palette.IsProbabilityWeight (μ i))
    (f : (∀ i, X i) → ℝ) (i : J) (x : ∀ j, X j) :
    mean (μ i) (fun v => P.resampledStep μ f (Function.update x i v)) =
      mean (piWeight (fun j : {j // j ≠ i} =>
        resampleWeight (μ j.val) (P j.val).label ((P j.val).label (x j.val))))
          (fun z => mean (μ i) (fun a => f ((Equiv.piSplitAt i X).symm (a, z)))) := by
  simp_rw [P.resampledStep_update μ f i x]
  rw [mean_resample (hμ i) (P i).label, mean_swap]

theorem resampledStep_completion (P : TypedProductPartition J X)
    {μ : ∀ i, X i → ℝ} (hμ : ∀ i, Palette.IsProbabilityWeight (μ i))
    {f : (∀ i, X i) → ℝ} {d : ℝ} (hdegree : TensorCompletionAtLeast μ f d) :
    TensorCompletionAtLeast μ (P.resampledStep μ f) d := by
  intro i x
  rw [P.mean_resampledStep_line hμ f i x]
  have hprob := isProbabilityWeight_pi (fun j : {j // j ≠ i} =>
    isProbabilityWeight_resampleWeight (hμ j.val) (P j.val).label ((P j.val).label (x j.val)))
  have hlocal (z : ∀ j : {j // j ≠ i}, X j.val) :
      d ≤ mean (μ i) (fun a => f ((Equiv.piSplitAt i X).symm (a, z))) := by
    have h := hdegree i ((Equiv.piSplitAt i X).symm (x i, z))
    simpa only [update_piSplitAt_symm] using h
  have h := mean_mono hprob.1 hlocal
  simpa only [mean_const hprob] using h

/-- Thresholding an actual resampled tensor loses at most the threshold
in every completion line, including inputs from zero-weight cells. -/
theorem threshold_completion (P : TypedProductPartition J X)
    {μ : ∀ i, X i → ℝ} (hμ : ∀ i, Palette.IsProbabilityWeight (μ i))
    {f : (∀ i, X i) → ℝ} (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    {d τ : ℝ} (hdegree : TensorCompletionAtLeast μ f d) (hτ : 0 ≤ τ) :
    TensorCompletionAtLeast μ (fun x => if τ ≤ P.resampledStep μ f x then 1 else 0) (d-τ) := by
  have hd := P.resampledStep_completion hμ hdegree
  intro i x
  have hpoint (v : X i) : P.resampledStep μ f (Function.update x i v) ≤
      τ + (if τ ≤ P.resampledStep μ f (Function.update x i v) then (1 : ℝ) else 0) := by
    by_cases hv : τ ≤ P.resampledStep μ f (Function.update x i v)
    · rw [ite_eq_left hv]
      exact (P.resampledProfile_mem_Icc hμ hf _).2.trans (by linarith only [hτ])
    · rw [ite_eq_right hv, add_zero]
      exact le_of_not_ge hv
  have hmean := mean_mono (hμ i).1 hpoint
  rw [mean_add, mean_const (hμ i)] at hmean
  linarith only [hd i x, hmean]

end TypedProductPartition
end SingletonTransfer.Regularity
