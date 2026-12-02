module

public import SingletonTransfer.Cherry.EvaluationModel
public import SingletonTransfer.Ramsey.FiniteLaws

/-!
# Ramsey homogenization of all bounded ordered observation shapes

The finite index bound is chosen before the common sample space, its pair
weights, every evaluation map, and all constituent relations.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Cherry

open WeightedKernel

universe u
attribute [local instance] Classical.propDecidable

def ObservationIndex (D : ℕ) := Unit ⊕ (Σ r : Fin (D+1), Face 2 (Fin (r.val+2)))

instance (D : ℕ) : Fintype (ObservationIndex D) := by
  unfold ObservationIndex
  infer_instance

def observationArity {D : ℕ} : ObservationIndex D → ℕ
  | .inl _ => 3
  | .inr i => i.1.val+2

def observationCode (Q : ℕ) {D : ℕ} : ObservationIndex D → Type
  | .inl _ => Finset (Fin 3 → Fin Q)
  | .inr _ => Unit

def observationOutcome (Q : ℕ) {D : ℕ} : ObservationIndex D → Type
  | .inl _ => Unit
  | .inr i => Fin i.1.val → Fin Q

instance (Q : ℕ) {D : ℕ} (i : ObservationIndex D) : Fintype (observationCode Q i) := by
  cases i <;> dsimp only [observationCode] <;> infer_instance

instance (Q : ℕ) {D : ℕ} (i : ObservationIndex D) : Nonempty (observationCode Q i) := by
  cases i <;> dsimp only [observationCode] <;> infer_instance

instance (Q : ℕ) {D : ℕ} (i : ObservationIndex D) : Fintype (observationOutcome Q i) := by
  cases i <;> dsimp only [observationOutcome] <;> infer_instance

namespace EvaluationModel

variable {Q D n : ℕ} {X : Type u} [Fintype X]

def ramseyCode (M : EvaluationModel Q (Fin n) X) :
    ∀ i : ObservationIndex D, Face (observationArity i) (Fin n) → observationCode Q i
  | .inl _, e => M.relation e
  | .inr _, _ => ()

def ramseyLaw (M : EvaluationModel Q (Fin n) X) :
    ∀ i : ObservationIndex D, Face (observationArity i) (Fin n) → observationOutcome Q i → ℝ
  | .inl _, _ => fun _ => 1
  | .inr i, e => M.shapeLaw i.2 e

theorem probability_ramseyLaw (M : EvaluationModel Q (Fin n) X)
    (i : ObservationIndex D) (e : Face (observationArity i) (Fin n)) :
    Palette.IsProbabilityWeight (M.ramseyLaw i e) := by
  cases i with
  | inl i =>
    constructor
    · intro x
      exact zero_le_one
    · simp only [ramseyLaw, observationOutcome, Finset.sum_const, Finset.card_univ,
        Fintype.card_unit, one_smul]
  | inr i => exact M.isProbabilityWeight_observationLaw i.2 _

end EvaluationModel

theorem exists_homogeneous_evaluation_model (Q D L : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ n : ℕ, ∀ (X : Type u) [Fintype X], ∀ M : EvaluationModel Q (Fin n) X,
      ∃ f : Fin L ↪o Fin n, (M.reindex f).Homogeneous D η := by
  obtain ⟨n, hn⟩ := Ramsey.exists_homogeneous_finite_laws
    (@observationArity D) (observationCode Q) (observationOutcome Q) L hη
  refine ⟨n, ?_⟩
  intro X inst M
  obtain ⟨f, hf⟩ := hn M.ramseyCode M.ramseyLaw M.probability_ramseyLaw
  refine ⟨f, ?_, ?_⟩
  · intro e e'
    exact (hf (.inl ()) e e').1
  · intro r hr p g g'
    let i : ObservationIndex D := .inr ⟨⟨r, by omega⟩, p⟩
    have h := (hf i (Face.ofOrderEmbedding g) (Face.ofOrderEmbedding g')).2
    change lawDistance
      (M.shapeLaw p (Face.map f.toEmbedding (Face.ofOrderEmbedding g)))
      (M.shapeLaw p (Face.map f.toEmbedding (Face.ofOrderEmbedding g'))) < η at h
    rw [← M.shapeLaw_reindex f p, ← M.shapeLaw_reindex f p,
      EvaluationModel.shapeLaw_ofOrderEmbedding, EvaluationModel.shapeLaw_ofOrderEmbedding] at h
    exact h

end SingletonTransfer.Cherry
