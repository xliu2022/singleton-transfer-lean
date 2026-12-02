module

public import SingletonTransfer.Regularity.FixedBoundaryReducedFamily
public import SingletonTransfer.Regularity.RankBalancedCompletionSchedule
public import SingletonTransfer.Regularity.RankThreeFinalParameters

/-!
# Actual finite-rank embedding and final counting parameters

The top error is fixed by the forbidden family before any alphabet is
chosen. The later alphabet supplies the lower embedding error, test count
and vertex cutoff. A smaller positive rank error also pays the complete
profile counting budget at the actual number of classes. Thus the same
actual hierarchy gives both the sharp balance used by extraction and the
one-test regularity used by the forbidden-embedding theorem.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open scoped BigOperators
open PartiteComplex LocalVertices FacePartition

universe u v w z

attribute [local instance] Classical.propDecidable

variable {ι : Type u} [Fintype ι] {C : ι → Type v} [∀ i, Fintype (C i)]

/-- Simultaneous embedding choices for a finite family. Its last field
is proved from genuine embeddings into the supplied original host. -/
structure RankEmbeddingParameters (r : ℕ)
    (F : ∀ i, KGraph (r + 2) (C i)) (τ : ℝ) where
  topError : ℝ
  topError_pos : 0 < topError
  lowerError : (ℕ → ℕ) → ℝ
  lowerError_pos : ∀ a, 0 < lowerError a
  tests : (ℕ → ℕ) → ℕ
  tests_pos : ∀ a, 0 < tests a
  cutoff : (ℕ → ℕ) → ℕ
  cutoff_pos : ∀ a, 0 < cutoff a
  free : ∀ (a : ℕ → ℕ) (n : ℕ), a 1 = 1 → (∀ j, 0 < a j) →
    cutoff a ≤ n →
    ∀ (I : Type) [Fintype I] [LinearOrder I] (V : I → Type w)
      [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] [DecidableEq (Sigma V)],
      (∀ i, Fintype.card (V i) = n) →
      ∀ (P : Labeling V (r + 1) a)
        (hsurj : ∀ e : Face (r + 1) I, Function.Surjective (P.topLabel e))
        (G : KGraph (r + 2) (Sigma V)),
        RegularCells P (fun _ => 1) (fun _ => lowerError a) →
        (∀ p : Profile I (r + 1) a, (fiber P p).Nonempty) →
        KGraph.FreeFamily F G →
        ∀ (p : Profile I r a) (haTop : 0 < a (r + 1)),
          ReducedGraph.FreeFamily F
            ((P.topFacePartition haTop hsurj).regularReduced
              (fun X => relation (P.truncate (Nat.le_succ r)) p X.val)
              (fun X => relation (P.truncate (Nat.le_succ r)) p X.val ∩
                hostRelation G X.val)
              (fun X _ => FaceTest (tests a) X) topError τ)

/-- All numerical schedules are defined at arbitrary input alphabets;
positive completion is the identity at every actual geometry alphabet. -/
theorem nonempty_rankEmbeddingParameters
    (r : ℕ) (F : ∀ i, KGraph (r + 2) (C i)) (hr : 1 ≤ r)
    {τ : ℝ} (hτ : 0 < τ) :
    Nonempty (RankEmbeddingParameters.{u, v, w} r F τ) := by
  obtain ⟨ε, hε, hfamily⟩ :=
    exists_top_tolerance_for_fixedBoundary_regularReduced_freeFamily.{u, v, 0, w}
      r F hr hτ
  choose η hη Q hQ N hN hfree using fun a : ℕ → ℕ =>
    hfamily (positiveCompletionAlphabet a) (positiveCompletionAlphabet_one a)
      (fun j _ => positiveCompletionAlphabet_pos a j)
  refine ⟨⟨ε, hε, η, hη, Q, hQ, N, hN, ?_⟩⟩
  intro a n ha1 ha hn I instI instOrd V instV instNonempty instSigma hsize
    P hsurj G hreg hfull hG p haTop
  have hnorm : positiveCompletionAlphabet a = a := by
    funext j
    unfold positiveCompletionAlphabet
    split
    next hj => simpa only [hj] using ha1.symm
    next _ => exact max_eq_right (ha j)
  have h := hfree a n hn
  rw [hnorm] at h
  exact h I V hsize P hsurj G hreg hfull hG p haTop

namespace RankEmbeddingParameters

variable {r : ℕ} {F : ∀ i, KGraph (r + 2) (C i)} {τ : ℝ}

/-- The embedding test count viewed as a full numerical schedule. -/
def testSchedule (E : RankEmbeddingParameters.{u, v, w} r F τ)
    (a : ℕ → ℕ) (_t : ℕ) : ℕ := E.tests a

omit [Fintype ι] [∀ i, Fintype (C i)] in
theorem testSchedule_pos (E : RankEmbeddingParameters.{u, v, w} r F τ)
    (a : ℕ → ℕ) (t : ℕ) : 0 < E.testSchedule a t := E.tests_pos a

/-- The actual embedding cutoff may be imposed after the complexity bound. -/
def cutoffSchedule (E : RankEmbeddingParameters.{u, v, w} r F τ)
    (a : ℕ → ℕ) (_t : ℕ) : ℕ := E.cutoff a

omit [Fintype ι] [∀ i, Fintype (C i)] in
theorem cutoffSchedule_pos (E : RankEmbeddingParameters.{u, v, w} r F τ)
    (a : ℕ → ℕ) (t : ℕ) : 0 < E.cutoffSchedule a t := E.cutoff_pos a

/-- One positive error schedule pays both the embedding error and the
full prefix counting budget at the actual final alphabet and class count. -/
def errorSchedule (E : RankEmbeddingParameters.{u, v, w} r F τ)
    (σ : ℝ) (a : ℕ → ℕ) (t j : ℕ) : ℝ :=
  rankCompletionError r a 1 t (fun _ => E.lowerError a) σ j

omit [Fintype ι] [∀ i, Fintype (C i)] in
theorem errorSchedule_pos (E : RankEmbeddingParameters.{u, v, w} r F τ)
    {σ : ℝ} (hσ : 0 < σ) (a : ℕ → ℕ) (t j : ℕ) :
    0 < E.errorSchedule σ a t j :=
  rankCompletionError_pos r a 1 t (E.lowerError_pos a) hσ

omit [Fintype ι] [∀ i, Fintype (C i)] in
theorem errorSchedule_le (E : RankEmbeddingParameters.{u, v, w} r F τ)
    (σ : ℝ) (a : ℕ → ℕ) (t j : ℕ) :
    E.errorSchedule σ a t j ≤ E.lowerError a :=
  rankCompletionError_le r a 1 t (fun _ => E.lowerError a) σ j

omit [Fintype ι] [∀ i, Fintype (C i)] in
/-- The explicit all-rank counting sum fits in the requested balance. -/
theorem errorSchedule_counting_budget
    (E : RankEmbeddingParameters.{u, v, w} r F τ)
    {σ : ℝ} (hσ : 0 < σ) (a : ℕ → ℕ) (t : ℕ) :
    (∑ j ∈ Finset.Icc 2 (r + 1), (t.choose j : ℝ) * E.errorSchedule σ a t j) *
      Nat.card (Profile (Fin t) (r + 1) a) ≤ σ := by
  have h := rankCompletionError_prefix_budget r a 1 t (fun _ => E.lowerError a) hσ
  exact h.trans (by linarith)

omit [Fintype ι] [∀ i, Fintype (C i)] in
/-- The genuine regularity of the final hierarchy yields sharp balance. -/
theorem good_balance (E : RankEmbeddingParameters.{u, v, w} r F τ)
    {Host : Type z} (S : RankHostGeometry.{w, z} r Host)
    {σ β : ℝ} (hσ : 0 < σ) (hσone : σ < 1)
    (hgood : S.Good (E.testSchedule S.alphabet (Fintype.card S.Index))
      (E.errorSchedule σ S.alphabet (Fintype.card S.Index)) β) :
    BalancedProfiles S.hierarchy σ := by
  have hstrong := hgood.tighten_balance (E.testSchedule_pos _ _)
    (fun j _ => (E.errorSchedule_pos hσ _ _ j).le) hσone
    (E.errorSchedule_counting_budget hσ _ _)
  exact hstrong.2.2.2.1

omit [Fintype ι] [∀ i, Fintype (C i)] in
/-- The same actual hierarchy meets the constant one-test error used by
the finite-family embedding theorem. -/
theorem good_one_test (E : RankEmbeddingParameters.{u, v, w} r F τ)
    {Host : Type z} (S : RankHostGeometry.{w, z} r Host)
    {σ β : ℝ}
    (hgood : S.Good (E.testSchedule S.alphabet (Fintype.card S.Index))
      (E.errorSchedule σ S.alphabet (Fintype.card S.Index)) β) :
    RegularCells S.hierarchy (fun _ => 1) (fun _ => E.lowerError S.alphabet) :=
  (hgood.1.one_test (E.testSchedule_pos _ _)).mono_error
    (fun j _ => E.errorSchedule_le σ _ _ j)

omit [Fintype ι] [∀ i, Fintype (C i)] in
/-- Original-host exclusion for every coherent lower profile of the
actual final geometry, with the exact scheduled tests and top error. -/
theorem free_of_geometry (E : RankEmbeddingParameters.{u, v, w} r F τ)
    {Host : Type z} (S : RankHostGeometry.{w, z} r Host)
    [DecidableEq (Sigma S.Vertex)] {σ β : ℝ}
    (hgood : S.Good (E.testSchedule S.alphabet (Fintype.card S.Index))
      (E.errorSchedule σ S.alphabet (Fintype.card S.Index)) β)
    (horder : E.cutoffSchedule S.alphabet (Fintype.card S.Index) ≤ S.order)
    (hsurj : ∀ e : Face (r + 1) S.Index,
      Function.Surjective (S.hierarchy.topLabel e))
    (G : KGraph (r + 2) (Sigma S.Vertex)) (hG : KGraph.FreeFamily F G)
    (p : Profile S.Index r S.alphabet) (haTop : 0 < S.alphabet (r + 1)) :
    ReducedGraph.FreeFamily F
      ((S.hierarchy.topFacePartition haTop hsurj).regularReduced
        (fun X => relation (S.hierarchy.truncate (Nat.le_succ r)) p X.val)
        (fun X => relation (S.hierarchy.truncate (Nat.le_succ r)) p X.val ∩
          hostRelation G X.val)
        (fun X _ => FaceTest (E.testSchedule S.alphabet (Fintype.card S.Index)) X)
        E.topError τ) := by
  let instVertexNonempty : ∀ i, Nonempty (S.Vertex i) := fun i =>
    Fintype.card_pos_iff.mp (by rw [S.class_card i]; exact S.order_pos)
  exact E.free S.alphabet S.order S.alphabet_one S.alphabet_pos_all horder
    S.Index S.Vertex S.class_card S.hierarchy hsurj G (E.good_one_test S hgood)
    hgood.2.2.2.2.1 hG p haTop

end RankEmbeddingParameters

end SingletonTransfer.Regularity.ComplexPartition
