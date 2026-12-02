module

public import SingletonTransfer.Cherry.IncidenceCoordinates
public import SingletonTransfer.Cherry.EvaluationModel
public import SingletonTransfer.Weighted.NestedLaws
public import SingletonTransfer.Reduced.SamplingProducts

/-!
# Counts of actual evaluation edges as tests of pair observation laws

The pair-coordinate product contains every source pair, including unused
pairs. The event is exactly the product of the source graph's edge tests.
Law replacement therefore has an error bounded by the sum over actual
source pairs, independently of the evaluation alphabet.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Cherry

open WeightedKernel Reduced.Sampling
open scoped BigOperators

universe u v
attribute [local instance] Classical.propDecidable
variable {r Q : ℕ}

def edgeFace (H : KGraph 3 (Fin (r+2))) (e : H.edges) : Face 3 (Fin (r+2)) :=
  ⟨e.val, H.uniform e.val e.property⟩

def edgeCoordinates (H : KGraph 3 (Fin (r+2))) :
    (H.edges × Fin 3) ↪ (Face 2 (Fin (r+2)) × Fin r) where
  toFun ei := edgeIncidence (edgeFace H ei.1) ei.2
  inj' := by
    rintro ⟨e,i⟩ ⟨e',i'⟩ heq
    have he : (edgeFace H e,i) = (edgeFace H e',i') :=
      edgeIncidence_injective (r := r) heq
    apply Prod.ext
    · apply Subtype.ext
      exact congrArg (fun z : Face 3 (Fin (r+2)) × Fin 3 => z.1.val) he
    · exact congrArg (fun z : Face 3 (Fin (r+2)) × Fin 3 => z.2) he

def edgeProduct (H : KGraph 3 (Fin (r+2)))
    (R : Face 3 (Fin (r+2)) → Finset (Fin 3 → Fin Q))
    (z : Face 2 (Fin (r+2)) → Fin r → Fin Q) : ℝ :=
  ∏ e : H.edges, indicator (R (edgeFace H e))
    (fun i => z (edgeCoordinates H (e,i)).1 (edgeCoordinates H (e,i)).2)

theorem edgeProduct_mem_Icc (H : KGraph 3 (Fin (r+2)))
    (R : Face 3 (Fin (r+2)) → Finset (Fin 3 → Fin Q))
    (z : Face 2 (Fin (r+2)) → Fin r → Fin Q) : edgeProduct H R z ∈ Set.Icc (0 : ℝ) 1 := by
  have h (e : H.edges) : indicator (R (edgeFace H e))
      (fun i => z (edgeCoordinates H (e,i)).1 (edgeCoordinates H (e,i)).2) ∈ Set.Icc (0 : ℝ) 1 := by
    unfold indicator
    split_ifs <;> norm_num
  exact ⟨Finset.prod_nonneg (fun e _ => (h e).1),
    Finset.prod_le_one₀ (fun e _ => (h e).1) (fun e _ => (h e).2)⟩

def lawCount (H : KGraph 3 (Fin (r+2)))
    (R : Face 3 (Fin (r+2)) → Finset (Fin 3 → Fin Q))
    (L : Face 2 (Fin (r+2)) → (Fin r → Fin Q) → ℝ) : ℝ :=
  mean (piWeight L) (edgeProduct H R)

theorem abs_lawCount_sub_le (H : KGraph 3 (Fin (r+2)))
    (R : Face 3 (Fin (r+2)) → Finset (Fin 3 → Fin Q))
    {L L' : Face 2 (Fin (r+2)) → (Fin r → Fin Q) → ℝ}
    (hL : ∀ p, Palette.IsProbabilityWeight (L p))
    (hL' : ∀ p, Palette.IsProbabilityWeight (L' p)) :
    |lawCount H R L - lawCount H R L'| ≤ ∑ p, lawDistance (L p) (L' p) :=
  (abs_mean_sub_le_lawDistance _ _ _ (fun z => by
    rw [abs_of_nonneg (edgeProduct_mem_Icc H R z).1]
    exact (edgeProduct_mem_Icc H R z).2)).trans (lawDistance_pi_le hL hL')

namespace EvaluationModel

variable {I : Type u} {X : Type v} [LinearOrder I] [Fintype X]

def count (M : EvaluationModel Q I X) (H : KGraph 3 (Fin (r+2)))
    (f : Fin (r+2) ↪o I) : ℝ :=
  mean (piWeight (fun p : Face 2 (Fin (r+2)) => M.weight (Face.map f.toEmbedding p)))
    (fun x => ∏ e : H.edges, indicator (M.relation (Face.map f.toEmbedding (edgeFace H e)))
      (fun i => M.evaluation (Face.map f.toEmbedding (edgeCoordinates H (e,i)).1)
        (f ((edgeFace H e).val.orderEmbOfFin (edgeFace H e).property i))
        (x (edgeCoordinates H (e,i)).1)))

theorem count_eq_lawCount (M : EvaluationModel Q I X) (H : KGraph 3 (Fin (r+2)))
    (f : Fin (r+2) ↪o I) :
    M.count H f = lawCount H (fun e => M.relation (Face.map f.toEmbedding e))
      (fun p => M.observationLaw p f) := by
  unfold lawCount observationLaw
  rw [← pushWeight_pi_map
    (fun (p : Face 2 (Fin (r+2))) (x : X) (j : Fin r) =>
      M.evaluation (Face.map f.toEmbedding p) (f (ObservationShape.external p j)) x)]
  rw [mean_pushWeight]
  unfold count
  apply congrArg (mean
    (piWeight (fun p : Face 2 (Fin (r+2)) => M.weight (Face.map f.toEmbedding p))))
  funext x
  unfold edgeProduct
  apply Finset.prod_congr rfl
  intro e _
  apply congrArg (indicator (M.relation (Face.map f.toEmbedding (edgeFace H e))))
  funext i
  exact congrArg (fun v => M.evaluation
    (Face.map f.toEmbedding (edgeIncidence (edgeFace H e) i).1)
    (f v) (x (edgeIncidence (edgeFace H e) i).1))
      (external_edgeIncidence (edgeFace H e) i).symm

end EvaluationModel
end SingletonTransfer.Cherry
