module

public import SingletonTransfer.Regularity.RankHostGeometrySourceAlternative
public import SingletonTransfer.Regularity.RationalRankSourceAlternative

/-! A computable actual raw-source complexity before every original host. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Regularity.RankHostGeometry

open scoped BigOperators
open ComplexPartition VertexRefinement WeightedKernel FacePartition
universe u v
attribute [local instance] Classical.propDecidable

theorem rational_source_alternative_bound
    (r c q t : ℕ) (a : ℕ → ℕ) (hc : 0 < c) (hq : 0 < q)
    (ha1 : a 1 = 1) (ha : ∀ j ∈ Finset.Icc 2 (r + 1), 0 < a j)
    {σ γ ν : ℚ} (hσ : σ < 1) (hγ : 0 < γ) (hν : 0 < ν) :
    let T := rationalRankSourceBound (r+2) c q t a σ γ
    0 < T ∧ ∃ N : ℕ, 0 < N ∧
      ∀ (Host : Type v) [Fintype Host] [DecidableEq Host]
        (S : RankHostGeometry.{u, v} r Host),
        Fintype.card S.Index ≤ t → S.alphabet = a → N ≤ S.order →
        BalancedProfiles S.hierarchy σ →
        2 * (r + 2).choose 2 ≤ Fintype.card S.Index → S.DiscardBudget (1 / 2) →
        ∀ H : Finset Host → Fin c,
          ∃ A : FacePartition (r + 2) S.Index S.Vertex,
            A.CapturesHierarchy S.hierarchy ∧ (∀ X, A.size X ≤ T) ∧
            (((ν / ((c : ℝ) + 1)) ^ 2 * Fintype.card (Face (r + 2) S.Index) <
                A.familyEnergy (fun j e => labelCell (S.rankSource H e) j) -
                  hierarchyColourEnergy S.hierarchy (S.rankSource H) ∧
              (S.toState H).energy (hostEdgeWeight (r + 2)) +
                  2 * rankRepairedGain (r + 2) c ν <
                (FixedHostState.ofPartition (S.rawPartition A) H).energy
                  (hostEdgeWeight (r + 2))) ∨
              S.SourceSuccess H q γ ν) := by
  obtain ⟨hT, N, hN, hsource⟩ :=
    rational_rank_source_alternative_bound.{0, u} (r + 2) c q t a
      (by omega) hc hq ha1 ha hσ hγ hν
  refine ⟨hT, N, hN, ?_⟩
  intro Host instHost instHostDecEq S hcount halphabet hn hbalance hcollision hdiscard H
  subst a
  obtain ⟨A, hcapture, hA, hchoice⟩ := hsource S.Index hcount S.order hn S.Vertex
    S.class_card S.hierarchy hbalance (S.rankSource H)
  refine ⟨A, hcapture, hA, ?_⟩
  rcases hchoice with hhigh | hsuccess
  · refine Or.inl ⟨hhigh, ?_⟩
    have hretained : (1 / 2 : ℝ) * Fintype.card Host ≤ Fintype.card (Sigma S.Vertex) := by
      simpa only [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num] using
        S.retained_card_ge hdiscard
    have hgain := partitionColourEnergy_host_rank_gain_of_half_retention
      (k := r + 2) (c := c) (h := S.order) (δ := ν / ((c : ℝ) + 1))
      S.embedding S.outside H S.hierarchy A (by omega) S.class_card S.index_pos
      hcollision S.order_pos S.host_card_pos hretained hhigh
    rw [S.energy_toState, FixedHostState.energy_ofPartition,
      two_mul_rankRepairedGain]
    exact hgain
  · exact Or.inr hsuccess


end SingletonTransfer.Regularity.RankHostGeometry
