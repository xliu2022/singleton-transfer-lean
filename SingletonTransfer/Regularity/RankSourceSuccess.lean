module

public import SingletonTransfer.Regularity.GeneralRankSourceEnergyAlternative

/-!
# Actual arbitrary-rank source success and its uniform alternative

The successful branch contains a real source on the unchanged lower
hierarchy, regular at its own actual densities and within the true total
face-edit budget. The other branch constructs a genuine captured raw
refinement with an alphabet-independent average energy increment.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open scoped BigOperators
open PartiteComplex FacePartition WeightedKernel Reduced.Sampling

universe u v

attribute [local instance] Classical.propDecidable

/-- An actual source on the same faces of rank k, regular on each nonempty
lower boundary and differing from the original source within the true total
face-edit budget. -/
def RankSourceSuccess
    {I : Type u} [Fintype I] [LinearOrder I] {V : I → Type v}
    [∀ i, Fintype (V i)] {a : ℕ → ℕ} {k c : ℕ}
    (P : Labeling V (k - 1) a)
    (f : ∀ e : Face k I, LocalVertices V e.val → Fin c)
    (q : ℕ) (γ ν : ℝ) (n : ℕ) : Prop :=
  ∃ g : ∀ e : Face k I, LocalVertices V e.val → Fin c,
    (∀ e p, (relation P p e.val).Nonempty → ∀ j,
      RegularOn ((relation P p e.val).filter (fun x => g e x = j))
        (relation P p e.val) (FaceTest q e)
        (relativeDensity ((relation P p e.val).filter (fun x => g e x = j))
          (relation P p e.val)) γ) ∧
    (∑ e, ((changedLabels (f e) (g e)).card : ℝ)) ≤
      ν * Fintype.card (Face k I) * (n : ℝ) ^ k

/-- All numerical bounds precede the actual index type, equal vertex
classes, balanced lower hierarchy and original source. A successful
source or a strict energy increment is constructed as an output. -/
theorem exists_rank_source_alternative_bound
    (k c q t : ℕ) (a : ℕ → ℕ) (hk : 2 ≤ k) (hc : 0 < c) (hq : 0 < q)
    (ha1 : a 1 = 1) (ha : ∀ j ∈ Finset.Icc 2 (k - 1), 0 < a j)
    {σ γ ν : ℝ} (hσ : σ < 1) (hγ : 0 < γ) (hν : 0 < ν) :
    ∃ T : ℕ, 0 < T ∧ ∃ N : ℕ, 0 < N ∧
      ∀ (I : Type u) [Fintype I] [LinearOrder I], Fintype.card I ≤ t →
        ∀ n : ℕ, N ≤ n →
          ∀ (V : I → Type v) [∀ i, Fintype (V i)],
            (∀ i, Fintype.card (V i) = n) →
            ∀ P : Labeling V (k - 1) a, BalancedProfiles P σ →
              ∀ f : ∀ e : Face k I, LocalVertices V e.val → Fin c,
                ∃ A : FacePartition k I V,
                  A.CapturesHierarchy P ∧ (∀ X, A.size X ≤ T) ∧
                  ((ν / ((c : ℝ) + 1)) ^ 2 * Fintype.card (Face k I) <
                    A.familyEnergy (fun j e => labelCell (f e) j) -
                      hierarchyColourEnergy P f ∨ RankSourceSuccess P f q γ ν n) := by
  obtain ⟨δraw, _hδraw, hraw⟩ :=
    exists_rank_source_or_average_energy_increment.{u, v} k c t a hk hc ha1 ha hσ hγ hν
  obtain ⟨T, hT, N, hN, hbuild⟩ := hraw q hq
  refine ⟨T, hT, N, hN, ?_⟩
  intro I instSourceIndex instSourceOrder hI n hn V instSourceFinite hsize P hbalance f
  have instGeneralSourceNonempty : ∀ i, Nonempty (V i) := fun i =>
    Fintype.card_pos_iff.mp (by rw [hsize i]; exact hN.trans_le hn)
  obtain ⟨A, _hAP, hcapture, hsizeA, _hweak, hchoice⟩ :=
    hbuild I hI n hn V hsize P hbalance f
  exact ⟨A, hcapture, hsizeA, hchoice⟩

end SingletonTransfer.Regularity.ComplexPartition
