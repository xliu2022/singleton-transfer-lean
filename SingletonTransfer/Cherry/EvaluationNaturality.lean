module

public import SingletonTransfer.Cherry.ReferencePalette
public import SingletonTransfer.Cherry.ObservationCounts

/-! Ordered restrictions preserve the actual completion, homogeneity, and count data. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Cherry.EvaluationModel

open WeightedKernel Regularity

universe u v w
attribute [local instance] Classical.propDecidable
variable {Q D r : ℕ} {I : Type u} {J : Type v} {X : Type w}
  [LinearOrder I] [LinearOrder J] [Fintype X]

theorem faceTuple_map_apply (e : Face 3 J) (f : J ↪o I) (i : Fin 3) :
    KGraph.faceTuple (Face.map f.toEmbedding e).val (Face.map f.toEmbedding e).property i =
      Face.map f.toEmbedding (KGraph.faceTuple e.val e.property i) :=
  (congrFun (KGraph.faceTuple_map e.val e.property f) i).symm

theorem constituent_reindex (M : EvaluationModel Q I X) (f : J ↪o I) (e : Face 3 J) :
    (M.reindex f).constituent e = M.constituent (Face.map f.toEmbedding e) := by
  funext x
  dsimp only [constituent, reindex]
  apply congrArg (indicator (M.relation (Face.map f.toEmbedding e)))
  funext i
  rw [faceTuple_map_apply e f i]
  congr 1
  exact (congrArg (fun g : Fin 3 ↪o I => g i)
    (KGraph.orderEmbOfFin_map e.val e.property f)).symm

theorem CompletionDense.reindex {M : EvaluationModel Q I X} {d : ℝ}
    (hM : M.CompletionDense d) (f : J ↪o I) : (M.reindex f).CompletionDense d := by
  intro e
  rw [constituent_reindex]
  have hw : (fun i => (M.reindex f).weight (KGraph.faceTuple e.val e.property i)) =
      (fun i => M.weight (KGraph.faceTuple (Face.map f.toEmbedding e).val
        (Face.map f.toEmbedding e).property i)) := by
    funext i
    rw [faceTuple_map_apply]
    rfl
  rw [hw]
  exact hM _

theorem Homogeneous.reindex {M : EvaluationModel Q I X} {η : ℝ}
    (hM : M.Homogeneous D η) (f : J ↪o I) : (M.reindex f).Homogeneous D η := by
  refine ⟨fun e e' => hM.1 _ _, ?_⟩
  intro r hr p g g'
  rw [observationLaw_reindex, observationLaw_reindex]
  exact hM.2 r hr p _ _

theorem threeGapLaw_reindex (M : EvaluationModel Q I X) (f : J ↪o I)
    (p : Face 2 J) (v : Fin 3 → J) :
    (M.reindex f).threeGapLaw p v = M.threeGapLaw (Face.map f.toEmbedding p) (f ∘ v) := rfl

theorem relationPalette_reindex (M : EvaluationModel Q I X) (f : J ↪o I) (e : Face 3 J) :
    (M.reindex f).relationPalette e = M.relationPalette (Face.map f.toEmbedding e) := rfl

theorem count_reindex (M : EvaluationModel Q I X) (f : J ↪o I)
    (H : KGraph 3 (Fin (r+2))) (g : Fin (r+2) ↪o J) :
    (M.reindex f).count H g = M.count H (g.trans f) := by
  rw [count_eq_lawCount, count_eq_lawCount]
  simp only [observationLaw_reindex]
  congr 1
  funext e
  exact congrArg M.relation (Face.map_comp g.toEmbedding f.toEmbedding e)

end SingletonTransfer.Cherry.EvaluationModel
