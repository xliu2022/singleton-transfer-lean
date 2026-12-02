module

public import SingletonTransfer.Regularity.ProductStepDegree

/-!
# Actual bounded-alphabet evaluation models for finite product tensors

Coordinate partitions are encoded in one alphabet fixed solely by the cut
error. Their actual cell averages preserve every original completion bound.
Thresholding gives a genuine finite relation on that common alphabet.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Regularity

open WeightedKernel

universe u v
attribute [local instance] Classical.propDecidable

structure FiniteStepTensor (Q : ℕ) (J : Type u) (X : J → Type v) where
  evaluation : ∀ i, X i → Fin Q
  values : (J → Fin Q) → ℝ
  bounded : ∀ a, values a ∈ Set.Icc (0 : ℝ) 1

namespace FiniteStepTensor

variable {Q : ℕ} {J : Type u} {X : J → Type v}

def value (S : FiniteStepTensor Q J X) (x : ∀ i, X i) : ℝ :=
  S.values (fun i => S.evaluation i (x i))

variable [Fintype J] [DecidableEq J]

def thresholdRelation (S : FiniteStepTensor Q J X) (τ : ℝ) : Finset (J → Fin Q) :=
  Finset.univ.filter fun a => τ ≤ S.values a

@[simp] theorem mem_thresholdRelation (S : FiniteStepTensor Q J X)
    (τ : ℝ) (a : J → Fin Q) : a ∈ S.thresholdRelation τ ↔ τ ≤ S.values a := by
  simp only [thresholdRelation, Finset.mem_filter, Finset.mem_univ, true_and]

theorem threshold_indicator (S : FiniteStepTensor Q J X) (τ : ℝ) (x : ∀ i, X i) :
    indicator (S.thresholdRelation τ) (fun i => S.evaluation i (x i)) =
      if τ ≤ S.value x then 1 else 0 := by
  simp only [indicator, mem_thresholdRelation, value]
  by_cases hx : τ ≤ S.values (fun i => S.evaluation i (x i)) <;>
    simp only [hx, ite_true, ite_false]

variable [∀ i, Fintype (X i)]

theorem threshold_completion (S : FiniteStepTensor Q J X)
    {μ : ∀ i, X i → ℝ} (hμ : ∀ i, Palette.IsProbabilityWeight (μ i))
    {d τ : ℝ} (hdegree : TensorCompletionAtLeast μ S.value d) (hτ : 0 ≤ τ) :
    TensorCompletionAtLeast μ
      (fun x => indicator (S.thresholdRelation τ) (fun i => S.evaluation i (x i))) (d-τ) := by
  intro i x
  have hpoint (v : X i) : S.value (Function.update x i v) ≤
      τ + indicator (S.thresholdRelation τ)
        (fun j => S.evaluation j (Function.update x i v j)) := by
    rw [threshold_indicator]
    by_cases hv : τ ≤ S.value (Function.update x i v)
    · rw [ite_eq_left hv]
      exact (S.bounded _).2.trans (by linarith only [hτ])
    · rw [ite_eq_right hv, add_zero]
      exact le_of_not_ge hv
  have h := mean_mono (hμ i).1 hpoint
  rw [mean_add, mean_const (hμ i)] at h
  linarith only [hdegree i x, h]

end FiniteStepTensor

namespace TypedProductPartition

variable {Q : ℕ} {J : Type u} {X : J → Type v} [Fintype J] [DecidableEq J]
  [∀ i, Fintype (X i)]

def finiteStepTensor (P : TypedProductPartition J X) (hP : ∀ i, (P i).size ≤ Q)
    (μ : ∀ i, X i → ℝ) (hμ : ∀ i, Palette.IsProbabilityWeight (μ i))
    (f : (∀ i, X i) → ℝ) (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) :
    FiniteStepTensor Q J X where
  evaluation i x := Fin.castLE (hP i) ((P i).label x)
  values a := if ha : ∀ i, (a i).val < (P i).size then
    P.resampledProfile μ f (fun i => ⟨(a i).val, ha i⟩) else 0
  bounded a := by
    split_ifs with ha
    · exact P.resampledProfile_mem_Icc hμ hf _
    · exact ⟨le_rfl, zero_le_one⟩

theorem finiteStepTensor_value (P : TypedProductPartition J X) (hP : ∀ i, (P i).size ≤ Q)
    (μ : ∀ i, X i → ℝ) (hμ : ∀ i, Palette.IsProbabilityWeight (μ i))
    (f : (∀ i, X i) → ℝ) (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) :
    (P.finiteStepTensor hP μ hμ f hf).value = P.resampledStep μ f := by
  funext x
  have hvalid : ∀ i, (Fin.castLE (hP i) ((P i).label (x i))).val < (P i).size :=
    fun i => ((P i).label (x i)).isLt
  simp only [FiniteStepTensor.value, finiteStepTensor, dite_eq_left hvalid,
    resampledStep]
  apply congrArg (P.resampledProfile μ f)
  funext i
  apply Fin.ext
  rfl

end TypedProductPartition

/-- A genuine finite evaluation tensor, whose colour bound precedes every
probability space, approximates the original tensor and preserves all its
completion minima simultaneously. -/
theorem exists_finite_step_tensor {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : ℕ, 0 < Q ∧
      ∀ (J : Type u) [Fintype J] [DecidableEq J] (X : J → Type v)
        [∀ i, Fintype (X i)] (μ : ∀ i, X i → ℝ),
        (∀ i, Palette.IsProbabilityWeight (μ i)) →
        ∀ f : (∀ i, X i) → ℝ, (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) →
          ∃ S : FiniteStepTensor Q J X,
            ProductCutBound μ (fun x => f x - S.value x) ε ∧
              ∀ d, TensorCompletionAtLeast μ f d → TensorCompletionAtLeast μ S.value d := by
  obtain ⟨Q, hQ, happ⟩ := exists_product_cut_approximation hε
  refine ⟨Q, hQ, ?_⟩
  intro J _ _ X _ μ hμ f hf
  obtain ⟨P, hP, hcut⟩ := happ J X μ hμ f hf
  refine ⟨P.finiteStepTensor hP μ hμ f hf, ?_, ?_⟩
  · rw [P.finiteStepTensor_value]
    exact P.resampledStep_cut_bound hμ hcut
  · intro d hd
    rw [P.finiteStepTensor_value]
    exact P.resampledStep_completion hμ hd

end SingletonTransfer.Regularity
