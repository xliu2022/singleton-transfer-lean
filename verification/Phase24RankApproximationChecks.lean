module

public import SingletonTransfer.Regularity.RankColourApproximation

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.Phase24RankApproximationChecks

open scoped BigOperators
open ComplexPartition PartiteComplex

attribute [local instance] Classical.propDecidable

private def eightPairColours (j : ℕ) : ℕ := if j = 1 then 1 else 8

/-- The source tolerance precedes arbitrary clusters, lower labels and
two-colour pair data. The actual eight-colour extension preserves the old
hierarchy and decodes to the source with at most half of each boundary lost. -/
example (I : Type) [Fintype I] [LinearOrder I] :
    ∃ δsrc : ℝ, 0 < δsrc ∧ ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
      ∀ (V : I → Type) [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)],
        (∀ i, Fintype.card (V i) = n) →
        ∀ (P : Labeling V 1 eightPairColours)
          (f : ∀ e : Face 2 I, LocalVertices V e.val → Fin 2),
          (∀ e p, (relation P p e.val).Nonempty → ∀ i,
            RegularOn ((relation P p e.val).filter (fun x => f e x = i))
              (relation P p e.val) (FacePartition.FaceTest 2 e)
              (relativeDensity ((relation P p e.val).filter (fun x => f e x = i))
                (relation P p e.val)) δsrc) →
          ∃ (Q : Labeling V 2 eightPairColours)
            (decode : ∀ e : Face 2 I, Profile e.val 1 eightPairColours → Fin 8 → Fin 2),
            Q.truncate (by decide : 1 ≤ 2) = P ∧
            RegularCells Q (fun _ => 2) (fun _ => 1 / 100) ∧ EquitableCells Q ∧
            (∀ e p, (((relation P p e.val).filter
              (fun x => f e x ≠ decode e (restrictProfile p e.val) (Q.topLabel e x))).card : ℝ) ≤
                (1 / 2 : ℝ) * (relation P p e.val).card) := by
  obtain ⟨δsrc, hδsrc, N, hN, h⟩ :=
    exists_regular_equitable_rank_colour_approximation_bound
      1 2 2 I eightPairColours (fun _ => 1 / 100) (by decide) (by decide)
      (by norm_num [eightPairColours])
      (by
        intro j hj
        have hj2 : j = 2 := by simpa using hj
        subst j
        norm_num [eightPairColours])
      (by decide) (by intro j hj; norm_num) (by norm_num)
  refine ⟨δsrc, hδsrc, N, hN, ?_⟩
  intro n hn V instV instNonempty hsize P f hsource
  have hreg : RegularCells P (fun _ => 2) (fun _ => 1 / 100) :=
    RegularCells.of_rank_le_one P _ _ le_rfl
  have heq : EquitableCells P := EquitableCells.of_rank_le_one P le_rfl
  have hbudget : (∑ j ∈ Finset.Icc 2 1,
      ((Fintype.card I).choose j : ℝ) * (1 / 100 : ℝ)) ≤
        (1 / 2 : ℝ) / Fintype.card (Profile I 1 eightPairColours) := by
    norm_num
    positivity
  have hout := h n hn V hsize P hreg heq hbudget f hsource
  norm_num only [eightPairColours, Nat.reduceAdd, Nat.reduceEqDiff, ite_false,
    Nat.cast_ofNat, show (2 * 2 / 8 : ℝ) = 1 / 2 by norm_num] at hout
  exact hout

end SingletonTransfer.Regularity.Phase24RankApproximationChecks
