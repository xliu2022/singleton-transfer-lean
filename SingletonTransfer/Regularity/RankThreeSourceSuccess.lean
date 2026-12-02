module

public import SingletonTransfer.Regularity.RankThreeSourceEnergyAlternative
public import SingletonTransfer.Regularity.ScheduledRankTwoApproximation

/-!
# Actual successful triple-source repair and its bounded alternative

The successful branch contains an actual repaired source regular on every
nonempty boundary of the same pair hierarchy, at its own density. A bounded
actual refinement either supplies this source or exhibits strict average
energy gain. Both numerical cutoffs precede every actual vertex system.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open scoped BigOperators
open PartiteComplex FacePartition WeightedKernel Reduced.Sampling

universe u v

attribute [local instance] Classical.propDecidable

/-- An actual source on the same triple faces, regular on each nonempty
pair boundary and differing from the original source within the true total
face-edit budget. -/
def RankThreeSourceSuccess
    {I : Type u} [Fintype I] [LinearOrder I] {V : I → Type v}
    [∀ i, Fintype (V i)] {a : ℕ → ℕ} {c : ℕ}
    (P : Labeling V 2 a)
    (f : ∀ e : Face 3 I, LocalVertices V e.val → Fin c)
    (q : ℕ) (γ ν : ℝ) (n : ℕ) : Prop :=
  ∃ g : ∀ e : Face 3 I, LocalVertices V e.val → Fin c,
    (∀ e p, (relation P p e.val).Nonempty → ∀ j,
      RegularOn ((relation P p e.val).filter (fun x => g e x = j))
        (relation P p e.val) (FaceTest q e)
        (relativeDensity ((relation P p e.val).filter (fun x => g e x = j))
          (relation P p e.val)) γ) ∧
    (∑ e, ((changedLabels (f e) (g e)).card : ℝ)) ≤
      ν * Fintype.card (Face 3 I) * (n : ℝ) ^ 3

/-- The actual raw-refinement bound and class-order cutoff precede all
actual finite indices, classes, balanced pair hierarchies and sources.
The successful branch is constructed; a small energy gap is not assumed. -/
theorem exists_rankThree_source_alternative_bound
    (c M q t : ℕ) (hc : 0 < c) (hM : 0 < M) (hq : 0 < q)
    {γ ν : ℝ} (hγ : 0 < γ) (hν : 0 < ν) :
    ∃ T : ℕ, 0 < T ∧ ∃ N : ℕ, 0 < N ∧
      ∀ (I : Type u) [Fintype I] [LinearOrder I], Fintype.card I ≤ t →
        ∀ n : ℕ, N ≤ n →
          ∀ (V : I → Type v) [∀ i, Fintype (V i)],
            (∀ i, Fintype.card (V i) = n) →
            ∀ P : Labeling V 2 (rankTwoAlphabet M), BalancedProfiles P (1 / 2) →
              ∀ f : ∀ e : Face 3 I, LocalVertices V e.val → Fin c,
                ∃ A : FacePartition 3 I V,
                  A.CapturesHierarchy P ∧ (∀ X, A.size X ≤ T) ∧
                  ((ν / ((c : ℝ) + 1)) ^ 2 * Fintype.card (Face 3 I) <
                    A.familyEnergy (fun j e => labelCell (f e) j) -
                      hierarchyColourEnergy P f ∨
                    RankThreeSourceSuccess P f q γ ν n) := by
  obtain ⟨δraw, _hδraw, hraw⟩ :=
    exists_rankThree_source_or_average_energy_increment.{u, v}
      c (rankTwoAlphabet M) hc (rankTwoAlphabet_one M)
      (by simpa only [rankTwoAlphabet_two] using hM)
      (by norm_num : (1 / 2 : ℝ) < 1) hγ hν
  obtain ⟨T, hT, N, hN, hbuild⟩ := hraw q t hq
  refine ⟨T, hT, N, hN, ?_⟩
  intro I instSourceIndex instSourceOrder hI n hn V instSourceFinite hsize P hbalance f
  have instSourceNonempty : ∀ i, Nonempty (V i) := fun i =>
    Fintype.card_pos_iff.mp (by rw [hsize i]; exact hN.trans_le hn)
  obtain ⟨A, _hAP, hcapture, hsizeA, _hweak, hchoice⟩ :=
    hbuild I hI n hn V hsize P hbalance f
  exact ⟨A, hcapture, hsizeA, hchoice⟩

end SingletonTransfer.Regularity.ComplexPartition
