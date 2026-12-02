module

public import SingletonTransfer.Regularity.RationalRankSourceEnergy
public import SingletonTransfer.Regularity.RankSourceSuccess

/-! The actual source-success alternative at a computable numerical refinement bound. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Regularity.ComplexPartition

open scoped BigOperators
open PartiteComplex FacePartition WeightedKernel Reduced.Sampling
universe u v
attribute [local instance] Classical.propDecidable

theorem rational_rank_source_alternative_bound
    (k c q t : ℕ) (a : ℕ → ℕ) (hk : 2 ≤ k) (hc : 0 < c) (hq : 0 < q)
    (ha1 : a 1 = 1) (ha : ∀ j ∈ Finset.Icc 2 (k - 1), 0 < a j)
    {σ γ ν : ℚ} (hσ : σ < 1) (hγ : 0 < γ) (hν : 0 < ν) :
    let T := rationalRankSourceBound k c q t a σ γ
    0 < T ∧ ∃ N : ℕ, 0 < N ∧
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
  obtain ⟨hT,N,hN,hbuild⟩ :=
    rational_rank_source_or_average_energy_increment.{u,v} k c q t a hq hk hc ha1 ha hσ hγ hν
  refine ⟨hT,N,hN,?_⟩
  intro I instSourceIndex instSourceOrder hI n hn V instSourceFinite hsize P hbalance f
  have instGeneralSourceNonempty : ∀ i, Nonempty (V i) := fun i =>
    Fintype.card_pos_iff.mp (by rw [hsize i]; exact hN.trans_le hn)
  obtain ⟨A, _hAP, hcapture, hsizeA, _hweak, hchoice⟩ :=
    hbuild I hI n hn V hsize P hbalance f
  exact ⟨A, hcapture, hsizeA, hchoice⟩


end SingletonTransfer.Regularity.ComplexPartition
