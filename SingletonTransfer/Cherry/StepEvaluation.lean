module

public import SingletonTransfer.Cherry.TensorModel
public import SingletonTransfer.Hypergraph.PairCompletionCoordinates

/-!
# Genuine evaluation models from separately approximated constituents

Each pair--external-vertex evaluation is read from its unique triangle.
Thus the threshold relation and all-input completion degrees are exact.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Cherry.TensorModel

open WeightedKernel Regularity
open scoped BigOperators

universe u v
attribute [local instance] Classical.propDecidable
variable {I : Type u} {X : Type v} [LinearOrder I] [Fintype X] {Q r : ℕ}

def stepEvaluation (S : ∀ _e : Face 3 I, FiniteStepTensor Q (Fin 3) (fun _ => X))
    (hQ : 0 < Q) (p : Face 2 I) (v : I) : X → Fin Q :=
  if hv : v ∉ p.val then
    (S (p.completePair v hv)).evaluation (p.completionPosition v hv)
  else fun _ => ⟨0,hQ⟩

omit [Fintype X] in
theorem stepEvaluation_faceTuple
    (S : ∀ _e : Face 3 I, FiniteStepTensor Q (Fin 3) (fun _ => X)) (hQ : 0 < Q)
    (e : Face 3 I) (i : Fin 3) :
    stepEvaluation S hQ (KGraph.faceTuple e.val e.property i)
      (e.val.orderEmbOfFin e.property i) = (S e).evaluation i := by
  rw [stepEvaluation, dite_eq_left (Face.deletedOutside e i), Face.completionPosition_faceTuple,
    Face.completePair_faceTuple]

def thresholdModel (T : TensorModel I X)
    (S : ∀ _e : Face 3 I, FiniteStepTensor Q (Fin 3) (fun _ => X))
    (hQ : 0 < Q) (τ : ℝ) : EvaluationModel Q I X where
  weight := T.weight
  probability := T.probability
  evaluation := stepEvaluation S hQ
  relation e := (S e).thresholdRelation τ

theorem thresholdModel_constituent (T : TensorModel I X)
    (S : ∀ _e : Face 3 I, FiniteStepTensor Q (Fin 3) (fun _ => X))
    (hQ : 0 < Q) (τ : ℝ) (e : Face 3 I) (x : Fin 3 → X) :
    (T.thresholdModel S hQ τ).constituent e x = if τ ≤ (S e).value x then 1 else 0 := by
  unfold EvaluationModel.constituent thresholdModel
  simp_rw [stepEvaluation_faceTuple]
  exact (S e).threshold_indicator τ x

theorem thresholdModel_dense (T : TensorModel I X)
    (S : ∀ _e : Face 3 I, FiniteStepTensor Q (Fin 3) (fun _ => X))
    (hQ : 0 < Q) {d τ : ℝ} (hτ : 0 ≤ τ)
    (hd : ∀ e, TensorCompletionAtLeast (fun i => T.weight (KGraph.faceTuple e.val e.property i))
      (S e).value d) : (T.thresholdModel S hQ τ).CompletionDense (d-τ) := by
  intro e
  have h := (S e).threshold_completion (fun i => T.probability _) (hd e) hτ
  have he : (T.thresholdModel S hQ τ).constituent e =
      fun x => indicator ((S e).thresholdRelation τ) (fun i => (S e).evaluation i (x i)) := by
    funext x
    rw [thresholdModel_constituent, FiniteStepTensor.threshold_indicator]
  rw [he]
  exact h

theorem thresholdModel_count_lower (T : TensorModel I X)
    (S : ∀ _e : Face 3 I, FiniteStepTensor Q (Fin 3) (fun _ => X))
    (hQ : 0 < Q) {τ : ℝ} (hτ : 0 ≤ τ)
    (H : KGraph 3 (Fin (r+2))) (f : Fin (r+2) ↪o I) :
    τ^H.edges.card * (T.thresholdModel S hQ τ).count H f ≤
      (TensorModel.mk T.weight T.probability (fun e => (S e).value)
        (fun e _x => (S e).bounded _)).count H f := by
  rw [EvaluationModel.count_eq_tensorModel]
  unfold TensorModel.count
  rw [← mean_const_mul]
  apply mean_mono (isProbabilityWeight_pi (fun p => T.probability _)).1
  intro x
  have hp (e : H.edges) : 0 ≤ τ *
      (T.thresholdModel S hQ τ).constituent (Face.map f.toEmbedding (edgeFace H e))
        (fun i => x (KGraph.faceTuple (edgeFace H e).val (edgeFace H e).property i)) := by
    apply mul_nonneg hτ
    exact (T.thresholdModel S hQ τ).tensorModel.bounded _ _ |>.1
  have hle (e : H.edges) : τ *
      (T.thresholdModel S hQ τ).constituent (Face.map f.toEmbedding (edgeFace H e))
        (fun i => x (KGraph.faceTuple (edgeFace H e).val (edgeFace H e).property i)) ≤
      (S (Face.map f.toEmbedding (edgeFace H e))).value
        (fun i => x (KGraph.faceTuple (edgeFace H e).val (edgeFace H e).property i)) := by
    rw [thresholdModel_constituent]
    split_ifs with hx
    · simpa only [mul_one] using hx
    · simpa only [mul_zero, FiniteStepTensor.value] using (S _).bounded _ |>.1
  have hprod := Finset.prod_le_prod₀ (s := Finset.univ) (fun e _ => hp e) (fun e _ => hle e)
  simpa only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
    EvaluationModel.tensorModel] using hprod

end SingletonTransfer.Cherry.TensorModel
