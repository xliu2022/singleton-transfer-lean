module

public import SingletonTransfer.Regularity.FixedBoundaryReducedCounting
public import SingletonTransfer.Regularity.RankFinalParameters

/-!
# Uniform choices for actual counted lifts in the removal argument

The top tolerance precedes the entire lower alphabet vector. Every later
alphabet determines positive lower regularity, a top test count and a
class-order cutoff. The output counts distinct actual host embeddings
with their prescribed index projection.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open PartiteComplex LocalVertices FacePartition

universe u v w

attribute [local instance] Classical.propDecidable

variable {J : Type u} [Fintype J] [LinearOrder J]

/-- Proved uniform counting parameters for one finite target. -/
structure RankCountingParameters (r : ℕ) (F : KGraph (r + 2) J) (τ : ℝ) where
  topError : ℝ
  topError_pos : 0 < topError
  lowerError : (ℕ → ℕ) → ℝ
  lowerError_pos : ∀ a, 0 < lowerError a
  tests : (ℕ → ℕ) → ℕ
  tests_pos : ∀ a, 0 < tests a
  cutoff : (ℕ → ℕ) → ℕ
  cutoff_pos : ∀ a, 0 < cutoff a
  count : ∀ (a : ℕ → ℕ) (n : ℕ), a 1 = 1 → (∀ j, 0 < a j) →
    cutoff a ≤ n →
    ∀ (I : Type) [Fintype I] [LinearOrder I] (V : I → Type v)
      [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] [DecidableEq (Sigma V)],
      (∀ i, Fintype.card (V i) = n) →
      ∀ (P : Labeling V (r + 1) a)
        (hsurj : ∀ e : Face (r + 1) I, Function.Surjective (P.topLabel e))
        (G : KGraph (r + 2) (Sigma V)),
        RegularCells P (fun _ => 1) (fun _ => lowerError a) →
        (∀ p : Profile I (r + 1) a, (fiber P p).Nonempty) →
        ∀ (p : Profile I r a) (haTop : 0 < a (r + 1)),
          ∀ e : ReducedGraph.Embedding F
            ((P.topFacePartition haTop hsurj).regularReduced
              (fun X => relation (P.truncate (Nat.le_succ r)) p X.val)
              (fun X => relation (P.truncate (Nat.le_succ r)) p X.val ∩ hostRelation G X.val)
              (fun X _ => FaceTest (tests a) X) topError τ),
            ∃ E : Finset (KGraph.Embedding F G),
              fixedBoundaryCopyCoefficient F a τ * (n : ℝ) ^ Fintype.card J ≤ E.card ∧
              ∀ f ∈ E, ∀ j, (f j).fst = e.vertexMap j

/-- Actual strong counting supplies the complete record, including at
arbitrary input alphabets by positive completion. -/
theorem nonempty_rankCountingParameters
    (r : ℕ) (F : KGraph (r + 2) J) (hr : 1 ≤ r) {τ : ℝ} (hτ : 0 < τ) :
    Nonempty (RankCountingParameters.{u, v} r F τ) := by
  obtain ⟨ε, hε, hfamily⟩ :=
    exists_top_tolerance_for_fixedBoundary_regularReduced_counting.{u, 0, v}
      r F hr hτ
  choose η hη Q hQ N hN hcount using fun a : ℕ → ℕ =>
    hfamily (positiveCompletionAlphabet a) (positiveCompletionAlphabet_one a)
      (fun j _ => positiveCompletionAlphabet_pos a j)
  refine ⟨⟨ε, hε, η, hη, Q, hQ, N, hN, ?_⟩⟩
  intro a n ha1 ha hn I instI instOrd V instV instNonempty instSigma hsize
    P hsurj G hreg hfull p haTop e
  have hnorm : positiveCompletionAlphabet a = a := by
    funext j
    unfold positiveCompletionAlphabet
    split
    next hj => simpa only [hj] using ha1.symm
    next _ => exact max_eq_right (ha j)
  have h := hcount a n hn
  rw [hnorm] at h
  exact h I V hsize P hsurj G hreg hfull p haTop e

namespace RankCountingParameters

variable {r : ℕ} {F : KGraph (r + 2) J} {τ : ℝ}

omit [LinearOrder J] in
/-- Every actual good geometry meets the lower counting hypotheses with
the original one-test error and the same full hierarchy profile. -/
theorem count_of_geometry (parameters : RankCountingParameters.{u, v} r F τ)
    {Host : Type w} (S : RankHostGeometry.{v, w} r Host)
    [DecidableEq (Sigma S.Vertex)] {σ : ℝ}
    (hgood : S.Good (parameters.tests S.alphabet)
      (fun _ => parameters.lowerError S.alphabet) σ)
    (horder : parameters.cutoff S.alphabet ≤ S.order)
    (hsurj : ∀ e : Face (r + 1) S.Index, Function.Surjective (S.hierarchy.topLabel e))
    (G : KGraph (r + 2) (Sigma S.Vertex)) (p : Profile S.Index r S.alphabet)
    (haTop : 0 < S.alphabet (r + 1))
    (e : ReducedGraph.Embedding F
      ((S.hierarchy.topFacePartition haTop hsurj).regularReduced
        (fun X => relation (S.hierarchy.truncate (Nat.le_succ r)) p X.val)
        (fun X => relation (S.hierarchy.truncate (Nat.le_succ r)) p X.val ∩ hostRelation G X.val)
        (fun X _ => FaceTest (parameters.tests S.alphabet) X) parameters.topError τ)) :
    ∃ E : Finset (KGraph.Embedding F G),
      fixedBoundaryCopyCoefficient F S.alphabet τ * (S.order : ℝ) ^ Fintype.card J ≤ E.card ∧
      ∀ f ∈ E, ∀ j, (f j).fst = e.vertexMap j := by
  let : ∀ i, Nonempty (S.Vertex i) := fun i =>
    Fintype.card_pos_iff.mp (by rw [S.class_card i]; exact S.order_pos)
  exact parameters.count S.alphabet S.order S.alphabet_one S.alphabet_pos_all horder
    S.Index S.Vertex S.class_card S.hierarchy hsurj G
    (hgood.1.one_test (parameters.tests_pos _)) hgood.2.2.2.2.1 p haTop e

end RankCountingParameters

end SingletonTransfer.Regularity.ComplexPartition
