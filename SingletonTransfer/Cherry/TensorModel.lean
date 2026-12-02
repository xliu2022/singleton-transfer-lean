module

public import SingletonTransfer.Cherry.EvaluationNaturality
public import SingletonTransfer.Hypergraph.TriangleFaceSupports

/-! Actual bounded pair-variable tensors and their ordered graph counts. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Cherry

open WeightedKernel Regularity
open scoped BigOperators

universe u v w
attribute [local instance] Classical.propDecidable

structure TensorModel (I : Type u) [LinearOrder I] (X : Type v) [Fintype X] where
  weight : Face 2 I → X → ℝ
  probability : ∀ p, Palette.IsProbabilityWeight (weight p)
  tensor : Face 3 I → (Fin 3 → X) → ℝ
  bounded : ∀ e x, tensor e x ∈ Set.Icc (0 : ℝ) 1

namespace TensorModel

variable {I : Type u} {J : Type w} {X : Type v}
  [LinearOrder I] [LinearOrder J] [Fintype X] {r : ℕ}

def CompletionDense (T : TensorModel I X) (d : ℝ) : Prop :=
  ∀ e, TensorCompletionAtLeast (fun i => T.weight (KGraph.faceTuple e.val e.property i))
    (T.tensor e) d

def reindex (T : TensorModel I X) (f : J ↪o I) : TensorModel J X where
  weight p := T.weight (Face.map f.toEmbedding p)
  probability _ := T.probability _
  tensor e := T.tensor (Face.map f.toEmbedding e)
  bounded _ := T.bounded _

def count (T : TensorModel I X) (H : KGraph 3 (Fin (r+2))) (f : Fin (r+2) ↪o I) : ℝ :=
  mean (piWeight (fun p : Face 2 (Fin (r+2)) => T.weight (Face.map f.toEmbedding p)))
    (fun x => ∏ e : H.edges, T.tensor (Face.map f.toEmbedding (edgeFace H e))
      (fun i => x (KGraph.faceTuple (edgeFace H e).val (edgeFace H e).property i)))

theorem count_reindex (T : TensorModel I X) (f : J ↪o I)
    (H : KGraph 3 (Fin (r+2))) (g : Fin (r+2) ↪o J) :
    (T.reindex f).count H g = T.count H (g.trans f) := by
  simp only [count, reindex, Face.map_comp]
  rfl

end TensorModel

namespace EvaluationModel

variable {I : Type u} {X : Type v} [LinearOrder I] [Fintype X] {r Q : ℕ}

def tensorModel (M : EvaluationModel Q I X) : TensorModel I X where
  weight := M.weight
  probability := M.probability
  tensor := M.constituent
  bounded _ _ := by unfold constituent indicator; split_ifs <;> norm_num

theorem count_eq_tensorModel (M : EvaluationModel Q I X) (H : KGraph 3 (Fin (r+2)))
    (f : Fin (r+2) ↪o I) : M.count H f = M.tensorModel.count H f := by
  unfold count TensorModel.count
  apply congrArg (mean (piWeight (fun p : Face 2 (Fin (r+2)) => M.weight (Face.map f.toEmbedding p))))
  funext x
  apply Finset.prod_congr rfl
  intro e _
  change _ = M.constituent (Face.map f.toEmbedding (edgeFace H e)) _
  rw [← constituent_reindex M f (edgeFace H e)]
  rfl

end EvaluationModel
end SingletonTransfer.Cherry
