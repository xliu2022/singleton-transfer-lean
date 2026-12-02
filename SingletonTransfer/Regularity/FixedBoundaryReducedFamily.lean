module

public import SingletonTransfer.Regularity.FixedBoundaryReducedEmbedding
public import SingletonTransfer.Regularity.RankThreeReducedFamily

/-!
# One fixed-boundary reduced embedding scale for a finite family

The common top tolerance is selected before every lower alphabet. For
each later alphabet vector, one lower regularity error, test count and
vertex cutoff works for the entire family and every coherent lower
profile. Consequently a forbidden-free original host gives a genuinely
forbidden-free reduced graph above each fixed lower profile.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open scoped BigOperators
open PartiteComplex LocalVertices FacePartition

universe u v w z

attribute [local instance] Classical.propDecidable

variable {ι : Type u} [Fintype ι] {C : ι → Type v} [∀ i, Fintype (C i)]

/-- A single positive top tolerance works for the entire finite family
before the full lower alphabet vector is selected. Every actual fixed
lower-profile reduced graph is forbidden-free when the host is. -/
theorem exists_top_tolerance_for_fixedBoundary_regularReduced_freeFamily
    (r : ℕ) (F : ∀ i, KGraph (r + 2) (C i)) (hr : 1 ≤ r)
    {dmin : ℝ} (hdmin : 0 < dmin) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (a : ℕ → ℕ), a 1 = 1 →
      (∀ j ∈ Finset.Icc 2 (r + 1), 0 < a j) →
      ∃ η : ℝ, 0 < η ∧ ∃ Q : ℕ, 0 < Q ∧ ∃ N : ℕ, 0 < N ∧
        ∀ n : ℕ, N ≤ n →
          ∀ (I : Type w) [Fintype I] [LinearOrder I] (V : I → Type z)
            [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] [DecidableEq (Sigma V)],
            (∀ i, Fintype.card (V i) = n) →
            ∀ (P : Labeling V (r + 1) a)
              (hsurj : ∀ e : Face (r + 1) I, Function.Surjective (P.topLabel e))
              (G : KGraph (r + 2) (Sigma V)),
              RegularCells P (fun _ => 1) (fun _ => η) →
              (∀ p : Profile I (r + 1) a, (fiber P p).Nonempty) →
              KGraph.FreeFamily F G →
              ∀ (p : Profile I r a) (haTop : 0 < a (r + 1)),
                ReducedGraph.FreeFamily F
                  ((P.topFacePartition haTop hsurj).regularReduced
                    (fun X => relation (P.truncate (Nat.le_succ r)) p X.val)
                    (fun X => relation (P.truncate (Nat.le_succ r)) p X.val ∩ hostRelation G X.val)
                    (fun X _ => FaceTest Q X) ε dmin) := by
  let : ∀ i, LinearOrder (C i) := fun i =>
    LinearOrder.lift' (Fintype.equivFin (C i)) (Fintype.equivFin (C i)).injective
  choose ε hε hparameters using fun i =>
    exists_top_tolerance_for_fixedBoundary_regularReduced_embedding r (F i) hr hdmin
  refine ⟨finiteLowerBound ε, finiteLowerBound_pos ε hε, ?_⟩
  intro a ha1 ha
  choose η hη Q hQ N hN hlift using fun i => hparameters i a ha1 ha
  let Qall : ℕ := (∑ i, Q i) + 1
  let Nall : ℕ := (∑ i, N i) + 1
  have hQall (i : ι) : Q i ≤ Qall :=
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
      (Nat.le_succ _)
  have hNall (i : ι) : N i ≤ Nall :=
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
      (Nat.le_succ _)
  refine ⟨finiteLowerBound η, finiteLowerBound_pos η hη,
    Qall, Nat.succ_pos _, Nall, Nat.succ_pos _, ?_⟩
  intro n hn I instIndex instOrder V instVertex instNonempty instSigma hsize
    P hsurj G hreg hfull hfree p haTop i hi
  obtain ⟨e⟩ := hi
  let B := P.topFacePartition haTop hsurj
  let Ω : ∀ X : Face (r + 2) I, Finset (LocalVertices V X.val) :=
    fun X => relation (P.truncate (Nat.le_succ r)) p X.val
  let H : ∀ X : Face (r + 2) I, Finset (LocalVertices V X.val) :=
    fun X => Ω X ∩ hostRelation G X.val
  let e' := B.weakenRegularReducedEmbedding (F i) Ω H
    (hQ i) (hQall i) (finiteLowerBound_le ε i) e
  have hreg' : RegularCells P (fun _ => 1) (fun _ => η i) :=
    hreg.mono_error (fun _ _ => finiteLowerBound_le η i)
  obtain ⟨f, _⟩ := hlift i n ((hNall i).trans hn) I V hsize
    P hsurj G hreg' hfull p haTop e'
  exact hfree i ⟨f⟩

end SingletonTransfer.Regularity.ComplexPartition
