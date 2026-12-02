module

public import SingletonTransfer.Cherry.ObservationTheorem
public import SingletonTransfer.Cherry.TensorCounting
public import SingletonTransfer.Cherry.StepEvaluation

/-!
# Positive actual tensor counts from weighted palette seeds

The seed fixes a positive count before the product-cut error, the step
alphabet, and the required index order. Every constituent is approximated
separately, and the exact linear-support bound recovers a positive original count.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Cherry

open WeightedKernel Regularity

universe u v
attribute [local instance] Classical.propDecidable

theorem exists_positive_tensor_count
    {ι : Type v} (r : ι → ℕ) (F : ∀ i, KGraph 3 (Fin (r i+2)))
    (mmax hmax E : ℕ)
    (hm : ∀ i, Fintype.card (Face 2 (Fin (r i+2))) ≤ mmax)
    (hr : ∀ i, r i ≤ hmax) (hE : ∀ i, (F i).edges.card ≤ E)
    {d τ s : ℝ} (hτ : 0 < τ) (hτone : τ < 1) (hs : 0 < s)
    (hseed : ∀ (C : Type) [Fintype C] (P : Palette 3 C) (μ : C → ℝ),
      Palette.IsProbabilityWeight μ → P.CompletionDegreeAtLeast μ (d-2*τ) →
        ∃ i, s ≤ (F i).facePalette.homDensity P μ) :
    ∃ n : ℕ, 3 ≤ n ∧ ∀ (X : Type u) [Fintype X] [Nonempty X],
      ∀ T : TensorModel (Fin n) X, T.CompletionDense d →
        ∃ i, ∃ f : Fin (r i+2) ↪o Fin n, 0 < T.count (F i) f := by
  have hseed' : ∀ (C : Type) [Fintype C] (P : Palette 3 C) (μ : C → ℝ),
      Palette.IsProbabilityWeight μ → P.CompletionDegreeAtLeast μ ((d-τ)-τ) →
        ∃ i, s ≤ (F i).facePalette.homDensity P μ := by
    intro C _ P μ hμ hP
    apply hseed C P μ hμ
    convert hP using 1
    ring
  obtain ⟨c,hc,hobs⟩ := exists_positive_evaluation_count.{u,v} r F mmax hmax E hm hr hE
    hτ hτone hs hseed'
  let ε := τ^E*c/(2*((E : ℝ)+1))
  have hε : 0 < ε := by dsimp only [ε]; positivity
  obtain ⟨Q,hQ,happ⟩ := exists_finite_step_tensor.{0,u} hε
  obtain ⟨n,hn,hcount⟩ := hobs Q
  refine ⟨n,hn,?_⟩
  intro X _ _ T hT
  choose S hcut hdegree using fun e : Face 3 (Fin n) =>
    happ (Fin 3) (fun _ => X) (fun i => T.weight (KGraph.faceTuple e.val e.property i))
      (fun _ => T.probability _) (T.tensor e) (T.bounded e)
  have hthreshold : (T.thresholdModel S hQ τ).CompletionDense (d-τ) :=
    T.thresholdModel_dense S hQ hτ.le (fun e => hdegree e d (hT e))
  obtain ⟨i,f,hif⟩ := hcount X (T.thresholdModel S hQ τ) hthreshold
  let W := fun e : Face 3 (Fin n) => (S e).value
  have hW : ∀ e x, W e x ∈ Set.Icc (0 : ℝ) 1 := fun e _ => (S e).bounded _
  have hstep := T.thresholdModel_count_lower S hQ hτ.le (F i) f
  change τ^(F i).edges.card * (T.thresholdModel S hQ τ).count (F i) f ≤
    (T.withTensors W hW).count (F i) f at hstep
  have hlower : τ^E*c ≤ (T.withTensors W hW).count (F i) f := by
    have hp : τ^E ≤ τ^(F i).edges.card := pow_le_pow_of_le_one hτ.le hτone.le (hE i)
    exact ((mul_le_mul_of_nonneg_right hp hc.le).trans
      (mul_le_mul_of_nonneg_left hif (pow_nonneg hτ.le _))).trans hstep
  have herr := T.abs_count_sub_le W hW hcut (F i) f
  have herror : ((F i).edges.card : ℝ)*ε ≤ (E : ℝ)*ε :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hE i)) hε.le
  have heq : 2*((E : ℝ)+1)*ε = τ^E*c := by
    dsimp only [ε]
    field_simp
  refine ⟨i,f,?_⟩
  nlinarith only [hlower,(abs_le.mp herr).1,herror,heq,hε]

end SingletonTransfer.Cherry
