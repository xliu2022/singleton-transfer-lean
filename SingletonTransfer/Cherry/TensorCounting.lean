module

public import SingletonTransfer.Cherry.TensorModel
public import SingletonTransfer.Regularity.ProductCutReindex
public import SingletonTransfer.Constructions.LinearTensorCounting

/-! Product-cut errors telescope over the actual linearly intersecting triangle supports. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Cherry.TensorModel

open WeightedKernel Regularity
open scoped BigOperators

universe u v
attribute [local instance] Classical.propDecidable
variable {I : Type u} {X : Type v} [LinearOrder I] [Fintype X] [Nonempty X] {r : ℕ}

def withTensors (T : TensorModel I X) (W : Face 3 I → (Fin 3 → X) → ℝ)
    (hW : ∀ e x, W e x ∈ Set.Icc (0 : ℝ) 1) : TensorModel I X where
  weight := T.weight
  probability := T.probability
  tensor := W
  bounded := hW

theorem abs_count_sub_le (T : TensorModel I X) (W : Face 3 I → (Fin 3 → X) → ℝ)
    (hW : ∀ e x, W e x ∈ Set.Icc (0 : ℝ) 1) {ε : ℝ}
    (hcut : ∀ e, ProductCutBound (fun i => T.weight (KGraph.faceTuple e.val e.property i))
      (fun x => T.tensor e x - W e x) ε)
    (H : KGraph 3 (Fin (r+2))) (f : Fin (r+2) ↪o I) :
    |T.count H f - (T.withTensors W hW).count H f| ≤ (H.edges.card : ℝ)*ε := by
  let μ := fun p : Face 2 (Fin (r+2)) => T.weight (Face.map f.toEmbedding p)
  let A := fun e : H.edges => (edgeFace H e).triangleSupport
  let R := fun (e : H.edges) (x : A e → X) =>
    T.tensor (Face.map f.toEmbedding (edgeFace H e)) (x ∘ (edgeFace H e).triangleSupportEquiv)
  let S := fun (e : H.edges) (x : A e → X) =>
    W (Face.map f.toEmbedding (edgeFace H e)) (x ∘ (edgeFace H e).triangleSupportEquiv)
  have hc (e : H.edges) : ProductCutBound (fun p : A e => μ p.val) (fun x => R e x-S e x) ε := by
    have hlocal : ProductCutBound
        (fun i => μ (KGraph.faceTuple (edgeFace H e).val (edgeFace H e).property i))
        (fun x => T.tensor (Face.map f.toEmbedding (edgeFace H e)) x -
          W (Face.map f.toEmbedding (edgeFace H e)) x) ε := by
      have hw : (fun i => μ (KGraph.faceTuple (edgeFace H e).val (edgeFace H e).property i)) =
          (fun i => T.weight (KGraph.faceTuple (Face.map f.toEmbedding (edgeFace H e)).val
            (Face.map f.toEmbedding (edgeFace H e)).property i)) := by
        funext i
        rw [EvaluationModel.faceTuple_map_apply]
      rw [hw]
      exact hcut _
    exact hlocal.equiv_pullback (fun p : A e => μ p.val) (fun _ => T.probability _)
      (edgeFace H e).triangleSupportEquiv
  have hcountR : FiniteConstraints.tensorCount μ A R Finset.univ = T.count H f := by
    rfl
  have hcountS : FiniteConstraints.tensorCount μ A S Finset.univ = (T.withTensors W hW).count H f := by
    rfl
  have hlinear (e b : H.edges) (heb : e ≠ b) : (A e ∩ A b).card ≤ 1 := by
    have h := Face.triangleSupport_inter_card_le_one (edgeFace H e) (edgeFace H b)
      (fun heq => heb (Subtype.ext (congrArg (fun z : Face 3 (Fin (r+2)) => z.val) heq)))
    convert h using 1
    congr 1
    ext p
    simp only [Finset.mem_inter]
    rfl
  have h := FiniteConstraints.abs_tensorCount_sub_le
    (J := Face 2 (Fin (r+2))) (V := X) (E := H.edges)
    μ (fun _ => T.probability _) A R S
    (fun e _ => T.bounded _ _) (fun e _ => hW _ _) Finset.univ
    (fun e _ => (edgeFace H e).triangleSupport_nonempty)
    (fun e _ b _ heb => hlinear e b heb) (fun e _ => hc e)
  rw [hcountR,hcountS] at h
  simpa only [Finset.card_univ,Fintype.card_coe] using h

end SingletonTransfer.Cherry.TensorModel
