module

public import SingletonTransfer.Hypergraph.OrderedConfigurations
public import SingletonTransfer.Regularity.ProductEvaluationModel
public import SingletonTransfer.Weighted.LawMixture

/-!
# Actual cherry evaluation models and their ordered observation laws

Every pair has its own finite probability weight on a common finite sample
space. Evaluations at external indices and the ternary constituent relations
are actual functions and finite sets. Reindexing keeps these data unchanged.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Cherry

open WeightedKernel Regularity

universe u v w
attribute [local instance] Classical.propDecidable

structure EvaluationModel (Q : ℕ) (I : Type u) [LinearOrder I]
    (X : Type v) [Fintype X] where
  weight : Face 2 I → X → ℝ
  probability : ∀ p, Palette.IsProbabilityWeight (weight p)
  evaluation : Face 2 I → I → X → Fin Q
  relation : Face 3 I → Finset (Fin 3 → Fin Q)

namespace EvaluationModel

variable {Q r : ℕ} {I : Type u} {J : Type w} {X : Type v}
  [LinearOrder I] [LinearOrder J] [Fintype X]

def reindex (M : EvaluationModel Q I X) (f : J ↪o I) : EvaluationModel Q J X where
  weight p := M.weight (Face.map f.toEmbedding p)
  probability _ := M.probability _
  evaluation p i := M.evaluation (Face.map f.toEmbedding p) (f i)
  relation e := M.relation (Face.map f.toEmbedding e)

def constituent (M : EvaluationModel Q I X) (e : Face 3 I) (x : Fin 3 → X) : ℝ :=
  indicator (M.relation e) (fun i =>
    M.evaluation (KGraph.faceTuple e.val e.property i) (e.val.orderEmbOfFin e.property i) (x i))

def CompletionDense (M : EvaluationModel Q I X) (d : ℝ) : Prop :=
  ∀ e, TensorCompletionAtLeast
    (fun i => M.weight (KGraph.faceTuple e.val e.property i)) (M.constituent e) d

def observationLaw (M : EvaluationModel Q I X) (p : Face 2 (Fin (r+2)))
    (f : Fin (r+2) ↪o I) : (Fin r → Fin Q) → ℝ :=
  Palette.pushWeight
    (fun x j => M.evaluation (Face.map f.toEmbedding p) (f (ObservationShape.external p j)) x)
    (M.weight (Face.map f.toEmbedding p))

theorem isProbabilityWeight_observationLaw (M : EvaluationModel Q I X)
    (p : Face 2 (Fin (r+2))) (f : Fin (r+2) ↪o I) :
    Palette.IsProbabilityWeight (M.observationLaw p f) := (M.probability _).pushWeight _

theorem observationLaw_reindex (M : EvaluationModel Q I X) (g : J ↪o I)
    (p : Face 2 (Fin (r+2))) (f : Fin (r+2) ↪o J) :
    (M.reindex g).observationLaw p f = M.observationLaw p (f.trans g) := by
  have hp : Face.map g.toEmbedding (Face.map f.toEmbedding p) =
      Face.map (f.trans g).toEmbedding p := Face.map_comp _ _ _
  simp only [observationLaw, reindex, hp]
  rfl

def shapeLaw (M : EvaluationModel Q I X) (p : Face 2 (Fin (r+2)))
    (e : Face (r+2) I) : (Fin r → Fin Q) → ℝ :=
  M.observationLaw p (e.val.orderEmbOfFin e.property)

theorem shapeLaw_reindex (M : EvaluationModel Q I X) (g : J ↪o I)
    (p : Face 2 (Fin (r+2))) (e : Face (r+2) J) :
    (M.reindex g).shapeLaw p e = M.shapeLaw p (Face.map g.toEmbedding e) := by
  simp only [shapeLaw, observationLaw_reindex, Face.map_val]
  exact congrArg (M.observationLaw p) (KGraph.orderEmbOfFin_map e.val e.property g).symm

@[simp] theorem shapeLaw_ofOrderEmbedding (M : EvaluationModel Q I X)
    (p : Face 2 (Fin (r+2))) (f : Fin (r+2) ↪o I) :
    M.shapeLaw p (Face.ofOrderEmbedding f) = M.observationLaw p f := by
  rw [shapeLaw, Face.orderEmbOfFin_ofOrderEmbedding]

def Homogeneous (M : EvaluationModel Q I X) (D : ℕ) (η : ℝ) : Prop :=
  (∀ e e' : Face 3 I, M.relation e = M.relation e') ∧
    ∀ r, r ≤ D → ∀ p : Face 2 (Fin (r+2)),
      ∀ f g : Fin (r+2) ↪o I, lawDistance (M.observationLaw p f) (M.observationLaw p g) < η

end EvaluationModel
end SingletonTransfer.Cherry
