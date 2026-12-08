module

public import SingletonTransfer.Structure.AnchorAverages
public import SingletonTransfer.Structure.EditHomDensity

/-!
# Actual cross-part edits are bounded by the local tuple-rule error

An erroneous unordered edge gives all its distinct ordered enumerations.
The local test also permits collisions; their nonnegative contributions only
increase the error, so no collision correction is needed for the upper bound.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.AnchorWitnessSampling

open KGraph SamplingProbability
open scoped BigOperators symmDiff
attribute [local instance] Classical.propDecidable

variable {k q N : ℕ}

def TupleRootMeeting (label : Fin k → Option (Fin q)) : Prop := ∃ i, label i ≠ none

def TupleRootDistinct (label : Fin k → Option (Fin q)) : Prop :=
  ∀ i j, label i = label j → label i ≠ none → i = j

def tupleRuleError (edge : ℝ) (label : Fin k → Option (Fin q)) : ℝ :=
  if TupleRootMeeting label then (edge - if TupleRootDistinct label then 1 else 0) ^ 2 else 0

theorem tupleRuleError_nonneg (edge : ℝ) (label : Fin k → Option (Fin q)) :
    0 ≤ tupleRuleError edge label := by
  unfold tupleRuleError
  split
  · exact sq_nonneg _
  · exact le_refl 0

def tupleEdgeError (G : KGraph k (Fin N)) (label : Fin N → Option (Fin q)) (t : Fin k → Fin N) : ℝ :=
  tupleRuleError (if tupleEdge t ∈ G.edges then 1 else 0) (label ∘ t)

theorem rootAdmissible_tuple_iff (label : Fin N → Option (Fin q))
    (t : Fin k → Fin N) (ht : Function.Injective t) :
    RootAdmissible label (tupleEdge t) ↔
      TupleRootMeeting (label ∘ t) ∧ TupleRootDistinct (label ∘ t) := by
  rw [tupleEdge, rootAdmissible_image (label ∘ t) label t ht (fun _ => rfl)]
  simp only [RootAdmissible, Finset.mem_univ, true_and, forall_const,
    TupleRootMeeting, TupleRootDistinct]

theorem all_data_tuple_iff (label : Fin N → Option (Fin q)) (t : Fin k → Fin N) :
    (∀ x ∈ tupleEdge t, label x = none) ↔ ¬TupleRootMeeting (label ∘ t) := by
  simp only [tupleEdge, Finset.mem_image, Finset.mem_univ, true_and, TupleRootMeeting,
    Function.comp_def, not_exists, not_not]
  constructor
  · intro h i
    exact h (t i) ⟨i, rfl⟩
  · intro h x hx
    obtain ⟨i, rfl⟩ := hx
    exact h i

theorem mem_partitionJoin_tuple (G : KGraph k (Fin N)) (label : Fin N → Option (Fin q))
    (t : Fin k → Fin N) (ht : Function.Injective t) :
    tupleEdge t ∈ (partitionJoin label G).edges ↔
      (tupleEdge t ∈ G.edges ∧ ¬TupleRootMeeting (label ∘ t)) ∨
        (TupleRootMeeting (label ∘ t) ∧ TupleRootDistinct (label ∘ t)) := by
  have hc : (tupleEdge t).card = k := by
    rw [tupleEdge, Finset.card_image_of_injective _ ht, Finset.card_univ, Fintype.card_fin]
  rw [mem_partitionJoin, all_data_tuple_iff, rootAdmissible_tuple_iff label t ht, hc]
  simp only [true_and]

theorem tupleEdgeError_eq_disagreement (G : KGraph k (Fin N))
    (label : Fin N → Option (Fin q)) (t : Fin k → Fin N) (ht : Function.Injective t) :
    tupleEdgeError G label t =
      if tupleEdge t ∈ (editDifferenceGraph G (partitionJoin label G)).edges then 1 else 0 := by
  simp only [editDifferenceGraph, Finset.mem_symmDiff, mem_partitionJoin_tuple G label t ht]
  unfold tupleEdgeError tupleRuleError
  by_cases he : tupleEdge t ∈ G.edges <;>
    by_cases hm : TupleRootMeeting (label ∘ t) <;>
      by_cases hd : TupleRootDistinct (label ∘ t) <;> simp [he, hm, hd]

theorem finiteMean_tupleEdge_indicator (G : KGraph k (Fin N)) :
    finiteMean (fun t : Fin k → Fin N => if tupleEdge t ∈ G.edges then (1 : ℝ) else 0) =
      G.uniformValue := by
  have he : (Finset.univ.filter (fun t : Fin k → Fin N => tupleEdge t ∈ G.edges)) =
      G.toPalette.tuples := rfl
  rw [finiteMean, Finset.sum_boole, he, card_toPalette, G.uniformValue_eq]
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_mul]

/-- The actual labelled edit distance is bounded by the with-replacement local rule error. -/
theorem labeledEditDistance_le_tupleErrorMean (G : KGraph k (Fin N))
    (label : Fin N → Option (Fin q)) :
    labeledEditDistance G (partitionJoin label G) ≤ finiteMean (tupleEdgeError G label) := by
  rw [← uniformValue_editDifferenceGraph, ← finiteMean_tupleEdge_indicator]
  apply finiteMean_mono
  intro t
  by_cases he : tupleEdge t ∈ (editDifferenceGraph G (partitionJoin label G)).edges
  · have ht := injective_of_tupleEdge_card ((editDifferenceGraph G (partitionJoin label G)).uniform _ he)
    rw [← tupleEdgeError_eq_disagreement G label t ht]
  · simp only [ite_eq_right he]
    exact tupleRuleError_nonneg _ _

end SingletonTransfer.Structure.AnchorWitnessSampling
