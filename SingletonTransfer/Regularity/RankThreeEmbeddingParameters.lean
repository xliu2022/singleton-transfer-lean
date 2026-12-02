module

public import SingletonTransfer.Regularity.RankThreeReducedFamily
public import SingletonTransfer.Regularity.ScheduledRankTwoApproximation

/-!
# Constructed simultaneous rank-three embedding parameters

The finite-family strong embedding theorem supplies this parameter record.
The top error precedes the pair alphabet, while the lower error, test count
and cluster cutoff are functions of that final alphabet. Its exclusion
field is proved from actual embeddings into the original host.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open PartiteComplex LocalVertices FacePartition

universe u v

attribute [local instance] Classical.propDecidable

variable {ι : Type u} [Fintype ι] {C : ι → Type v} [∀ i, Fintype (C i)]

/-- Concrete simultaneous strong embedding choices for a finite family. -/
structure RankThreeEmbeddingParameters (F : ∀ i, KGraph 3 (C i)) (τ : ℝ) where
  topError : ℝ
  topError_pos : 0 < topError
  lowerError : ℕ → ℝ
  lowerError_pos : ∀ M, 0 < lowerError M
  tests : ℕ → ℕ
  tests_pos : ∀ M, 0 < tests M
  cutoff : ℕ → ℕ
  cutoff_pos : ∀ M, 0 < cutoff M
  free : ∀ (M n : ℕ) (hM : 0 < M), cutoff M ≤ n →
    ∀ (I : Type) [Fintype I] [LinearOrder I] (V : I → Type)
      [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] [DecidableEq (Sigma V)],
      (∀ i, Fintype.card (V i) = n) →
      ∀ (P : Labeling V 2 (rankTwoAlphabet M))
        (hsurj : ∀ e : Face 2 I, Function.Surjective (P.topLabel e))
        (G : KGraph 3 (Sigma V)),
        RegularCells P (fun _ => 1) (fun _ => lowerError M) → KGraph.FreeFamily F G →
          ReducedGraph.FreeFamily F
            ((P.pairFacePartition (by simpa only [rankTwoAlphabet_two] using hM) hsurj).regularReduced
              (fun _ => Finset.univ) (fun X => hostRelation G X.val)
              (fun X _ => FaceTest (tests M) X) topError τ)

/-- The parameter record is constructed, including its original-host
exclusion property, for every finite forbidden family and positive floor. -/
theorem nonempty_rankThreeEmbeddingParameters
    (F : ∀ i, KGraph 3 (C i)) {τ : ℝ} (hτ : 0 < τ) :
    Nonempty (RankThreeEmbeddingParameters F τ) := by
  obtain ⟨δ, hδ, hfamily⟩ :=
    exists_top_tolerance_for_rankThree_regularReduced_freeFamily.{u, v, 0, 0} F hτ
  choose η hη Q hQ N hN hfree using fun M : ℕ =>
    hfamily (max 1 M) (Nat.zero_lt_one.trans_le (Nat.le_max_left _ _))
  refine ⟨⟨δ, hδ, η, hη, Q, hQ, N, hN, ?_⟩⟩
  intro M n hM hn I instI instOrd V instV instNonempty instSigma hsize P hsurj G hreg hG
  have hmax : max 1 M = M := Nat.max_eq_right hM
  exact hfree M n hn I V hsize (rankTwoAlphabet M) (rankTwoAlphabet_one M)
    ((rankTwoAlphabet_two M).trans hmax.symm) P hsurj G hreg hG

end SingletonTransfer.Regularity.ComplexPartition
