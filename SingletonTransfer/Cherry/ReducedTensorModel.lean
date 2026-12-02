module

public import SingletonTransfer.Cherry.TensorModel
public import SingletonTransfer.Reduced.CompletionDegree

/-!
# An actual reduced graph as a common-space pair tensor model

A latent sample is a full independent assignment of all reduced classes.
The tensor reads only the class belonging to its pair coordinate. Every
positive actual graph count gives the required reduced embedding.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.ReducedGraph

open WeightedKernel Regularity Cherry
open scoped BigOperators

universe u
attribute [local instance] Classical.propDecidable
variable {I : Type u} [LinearOrder I] [Fintype I]

abbrev PairSample (R : ReducedGraph 3 I) := ∀ p, Fin (R.size p)

instance (R : ReducedGraph 3 I) : Nonempty R.PairSample := ⟨R.defaultSection⟩

def sampleWeight (R : ReducedGraph 3 I) : R.PairSample → ℝ :=
  piWeight (fun p => uniformFinWeight (R.size p))

theorem probability_sampleWeight (R : ReducedGraph 3 I) :
    Palette.IsProbabilityWeight R.sampleWeight :=
  isProbabilityWeight_pi (fun p => isProbabilityWeight_uniformFinWeight (R.size_pos p))

def tensorModel (R : ReducedGraph 3 I) : Cherry.TensorModel I R.PairSample where
  weight _ := R.sampleWeight
  probability _ := R.probability_sampleWeight
  tensor e x := indicator (R.tuples e) (fun i => x i (KGraph.faceTuple e.val e.property i))
  bounded _ _ := by unfold indicator; split_ifs <;> norm_num

theorem CompletionDense.tensorModel {R : ReducedGraph 3 I} {d : ℝ}
    (hR : R.CompletionDense d) : R.tensorModel.CompletionDense d := by
  intro e i x
  let y : R.Tuple e := fun j => x j (KGraph.faceTuple e.val e.property j)
  have hpoint (v : R.PairSample) :
      (fun j => Function.update x i v j (KGraph.faceTuple e.val e.property j)) =
        Function.update y i (v (KGraph.faceTuple e.val e.property i)) := by
    funext j
    by_cases hji : j = i
    · subst j
      simp only [Function.update_self]
    · simp only [Function.update_of_ne hji, y]
  change d ≤ mean R.sampleWeight (fun v => indicator (R.tuples e)
    (fun j => Function.update x i v j (KGraph.faceTuple e.val e.property j)))
  simp_rw [hpoint]
  rw [show R.sampleWeight = piWeight (fun p => uniformFinWeight (R.size p)) from rfl,
    mean_coordinate_lift (fun p => isProbabilityWeight_uniformFinWeight (R.size_pos p))
      (KGraph.faceTuple e.val e.property i)
      (fun a => indicator (R.tuples e) (Function.update y i a))]
  exact hR e i y

theorem embedding_of_tensor_count_pos (R : ReducedGraph 3 I) {r : ℕ}
    (H : KGraph 3 (Fin (r+2))) (f : Fin (r+2) ↪o I)
    (hcount : 0 < R.tensorModel.count H f) : Nonempty (Embedding H R) := by
  have hprob := isProbabilityWeight_pi
    (fun _p : Face 2 (Fin (r+2)) => R.probability_sampleWeight)
  obtain ⟨x,_hx,hx⟩ := exists_pos_weight_of_lt_mean hprob hcount
  let χ : R.PairSample := fun p =>
    if h : ∃ q : Face 2 (Fin (r+2)), Face.map f.toEmbedding q = p then x h.choose p
    else R.defaultSection p
  have hχ (q : Face 2 (Fin (r+2))) : χ (Face.map f.toEmbedding q) =
      x q (Face.map f.toEmbedding q) := by
    have h : ∃ q' : Face 2 (Fin (r+2)), Face.map f.toEmbedding q' = Face.map f.toEmbedding q :=
      ⟨q,rfl⟩
    have heq : h.choose = q := (Face.map f.toEmbedding).injective h.choose_spec
    dsimp only [χ]
    rw [dite_eq_left h,heq]
  have hedge (e : H.edges) :
      (fun i => x (KGraph.faceTuple (edgeFace H e).val (edgeFace H e).property i)
        (KGraph.faceTuple (Face.map f.toEmbedding (edgeFace H e)).val
          (Face.map f.toEmbedding (edgeFace H e)).property i)) ∈
        R.tuples (Face.map f.toEmbedding (edgeFace H e)) := by
    by_contra hn
    have hz : (∏ b : H.edges, R.tensorModel.tensor (Face.map f.toEmbedding (edgeFace H b))
        (fun i => x (KGraph.faceTuple (edgeFace H b).val (edgeFace H b).property i))) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ e) (ite_eq_right hn)
    change 0 < ∏ b : H.edges, R.tensorModel.tensor (Face.map f.toEmbedding (edgeFace H b))
      (fun i => x (KGraph.faceTuple (edgeFace H b).val (edgeFace H b).property i)) at hx
    exact (ne_of_gt hx) hz
  refine ⟨⟨f.toEmbedding,χ,?_⟩⟩
  intro e he
  let b : H.edges := ⟨e,he⟩
  have hb := hedge b
  change (fun i => χ (KGraph.faceTuple (Face.map f.toEmbedding (edgeFace H b)).val
    (Face.map f.toEmbedding (edgeFace H b)).property i)) ∈
      R.tuples (Face.map f.toEmbedding (edgeFace H b))
  have ht : (fun i => χ (KGraph.faceTuple (Face.map f.toEmbedding (edgeFace H b)).val
      (Face.map f.toEmbedding (edgeFace H b)).property i)) =
      (fun i => x (KGraph.faceTuple (edgeFace H b).val (edgeFace H b).property i)
        (KGraph.faceTuple (Face.map f.toEmbedding (edgeFace H b)).val
          (Face.map f.toEmbedding (edgeFace H b)).property i)) := by
    funext i
    let q := KGraph.faceTuple (edgeFace H b).val (edgeFace H b).property i
    have hface := EvaluationModel.faceTuple_map_apply (edgeFace H b) f i
    exact Eq.mpr (congrArg (fun p : Face 2 I => χ p = x q p) hface) (hχ q)
  rw [ht]
  exact hb

end SingletonTransfer.ReducedGraph
