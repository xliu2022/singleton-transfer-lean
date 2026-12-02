module

public import SingletonTransfer.Cherry.TensorCounting
public import SingletonTransfer.Reduced.CoordinateDensity
public import SingletonTransfer.Palette.CompletionFilling

/-!
# Uniform reduced constituents as actual tensor models

All reduced classes have the same actual alphabet. The common tensor
space is that alphabet itself, so positive tensor counts immediately
give reduced embeddings with every source vertex retained.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.ReducedGraph

open WeightedKernel Regularity Cherry
open scoped BigOperators

universe u
attribute [local instance] Classical.propDecidable
variable {I : Type u} [LinearOrder I] {M : ℕ}

def constituentTensor (C : Face 3 I → Palette 3 (Fin M)) (hM : 0 < M) :
    Cherry.TensorModel I (Fin M) where
  weight _ := uniformFinWeight M
  probability _ := isProbabilityWeight_uniformFinWeight hM
  tensor e := indicator (C e).tuples
  bounded _ _ := by unfold indicator; split_ifs <;> norm_num

theorem filled_constituentTensor_dense (C : Face 3 I → Palette 3 (Fin M))
    (hM : 0 < M) {D : ℝ} (hD : D ≤ 1) :
    (constituentTensor (fun e => (C e).fillCompletionLines D) hM).CompletionDense D := by
  intro e i x
  exact Palette.fillCompletionLines_degree (C e) hM hD i x

theorem embedding_of_constituentTensor_count_pos (C : Face 3 I → Palette 3 (Fin M))
    (hM : 0 < M) {r : ℕ} (H : KGraph 3 (Fin (r + 2)))
    (f : Fin (r + 2) ↪o I) (hcount : 0 < (constituentTensor C hM).count H f) :
    Nonempty (Embedding H (ofConstituents C hM)) := by
  have hprob := isProbabilityWeight_pi
    (fun _p : Face 2 (Fin (r + 2)) => isProbabilityWeight_uniformFinWeight hM)
  obtain ⟨x, _hx, hx⟩ := exists_pos_weight_of_lt_mean hprob hcount
  let χ : Face 2 I → Fin M := fun p =>
    if h : ∃ q : Face 2 (Fin (r + 2)), Face.map f.toEmbedding q = p then x h.choose
    else ⟨0, hM⟩
  have hχ (q : Face 2 (Fin (r + 2))) : χ (Face.map f.toEmbedding q) = x q := by
    have h : ∃ q' : Face 2 (Fin (r + 2)), Face.map f.toEmbedding q' = Face.map f.toEmbedding q := ⟨q, rfl⟩
    have heq : h.choose = q := (Face.map f.toEmbedding).injective h.choose_spec
    dsimp only [χ]
    rw [dite_eq_left h, heq]
  have hedge (e : H.edges) :
      (fun i => x (KGraph.faceTuple (edgeFace H e).val (edgeFace H e).property i)) ∈
        (C (Face.map f.toEmbedding (edgeFace H e))).tuples := by
    by_contra hn
    have hz : (∏ b : H.edges, (constituentTensor C hM).tensor
        (Face.map f.toEmbedding (edgeFace H b))
        (fun i => x (KGraph.faceTuple (edgeFace H b).val (edgeFace H b).property i))) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ e) (ite_eq_right hn)
    change 0 < ∏ b : H.edges, (constituentTensor C hM).tensor
      (Face.map f.toEmbedding (edgeFace H b))
      (fun i => x (KGraph.faceTuple (edgeFace H b).val (edgeFace H b).property i)) at hx
    exact (ne_of_gt hx) hz
  refine ⟨⟨f.toEmbedding, χ, ?_⟩⟩
  intro e he
  let b : H.edges := ⟨e, he⟩
  have hb := hedge b
  change (fun i => χ (KGraph.faceTuple (Face.map f.toEmbedding (edgeFace H b)).val
    (Face.map f.toEmbedding (edgeFace H b)).property i)) ∈
      (C (Face.map f.toEmbedding (edgeFace H b))).tuples
  have heq : (fun i => χ (KGraph.faceTuple (Face.map f.toEmbedding (edgeFace H b)).val
      (Face.map f.toEmbedding (edgeFace H b)).property i)) =
      (fun i => x (KGraph.faceTuple (edgeFace H b).val (edgeFace H b).property i)) := by
    funext i
    rw [EvaluationModel.faceTuple_map_apply]
    exact hχ _
  rwa [heq]

end SingletonTransfer.ReducedGraph
