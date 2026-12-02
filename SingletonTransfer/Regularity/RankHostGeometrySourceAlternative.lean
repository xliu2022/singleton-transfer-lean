module

public import SingletonTransfer.Regularity.RankHostGeometry
public import SingletonTransfer.Regularity.HostRankSourceSuccess
public import SingletonTransfer.Regularity.GeneralHostEnergyIncrement
public import SingletonTransfer.Regularity.GeneralRankIterationBudget

/-!
# Actual source success or a uniform raw gain on an arbitrary-rank geometry

All numerical bounds are selected before the actual host and geometry.
The alternative constructs a genuine captured raw partition. Its high
branch has the same alphabet-independent original-host gain used by the
finite iteration budget. Its successful branch supplies an actual source
on the original host with the requested weighted edit bound.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.RankHostGeometry

open scoped BigOperators
open ComplexPartition VertexRefinement WeightedKernel FacePartition

universe u v

attribute [local instance] Classical.propDecidable

variable {r : ℕ} {Host : Type v} [Fintype Host] [DecidableEq Host]

/-- Read the fixed original source on the actual retained crossing faces. -/
def rankSource (S : RankHostGeometry.{u, v} r Host) {c : ℕ}
    (H : Finset Host → Fin c) :
    ∀ e : Face (r + 2) S.Index, LocalVertices S.Vertex e.val → Fin c :=
  hostFaceSource (fun E => H (E.image S.embedding))

/-- A real regular source with a true total edit bound on this same
actual geometry. -/
def SourceSuccess (S : RankHostGeometry.{u, v} r Host) {c : ℕ}
    (H : Finset Host → Fin c) (q : ℕ) (γ ν : ℝ) : Prop :=
  RankSourceSuccess S.hierarchy (S.rankSource H) q γ ν S.order

/-- A successful geometry source lifts back to the original host,
retaining every original value outside its represented crossing faces. -/
theorem SourceSuccess.exists_host_source {S : RankHostGeometry.{u, v} r Host} {c q : ℕ}
    {H : Finset Host → Fin c} {γ ν : ℝ} (hs : S.SourceSuccess H q γ ν) (hν : 0 ≤ ν) :
    ∃ H' : Finset Host → Fin c,
      (∀ E, (¬ ∃ x : Σ e : Face (r + 2) S.Index, LocalVertices S.Vertex e.val,
        embeddedAssignmentEdge S.embedding x = E) → H' E = H E) ∧
      (∀ (e : Face (r + 2) S.Index) p, (relation S.hierarchy p e.val).Nonempty → ∀ j,
        RegularOn ((relation S.hierarchy p e.val).filter
          (fun x => H' ((LocalVertices.toEdge x).image S.embedding) = j))
          (relation S.hierarchy p e.val) (FaceTest q e)
          (relativeDensity ((relation S.hierarchy p e.val).filter
            (fun x => H' ((LocalVertices.toEdge x).image S.embedding) = j))
            (relation S.hierarchy p e.val)) γ) ∧
      mass (hostEdgeWeight (r + 2)) (changedLabels H H') ≤ ν :=
  RankSourceSuccess.exists_host_source (k := r + 2) (c := c) (q := q)
    (n := S.order) (γ := γ) (ν := ν) S.hierarchy H S.embedding S.class_card hν hs

/-- The actual source alternative, with both its average hierarchy gap
and the corresponding strict gain on the unchanged original host. -/
theorem exists_source_alternative_bound
    (r c q t : ℕ) (a : ℕ → ℕ) (hc : 0 < c) (hq : 0 < q)
    (ha1 : a 1 = 1) (ha : ∀ j ∈ Finset.Icc 2 (r + 1), 0 < a j)
    {σ γ ν : ℝ} (hσ : σ < 1) (hγ : 0 < γ) (hν : 0 < ν) :
    ∃ T : ℕ, 0 < T ∧ ∃ N : ℕ, 0 < N ∧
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
  obtain ⟨T, hT, N, hN, hsource⟩ :=
    exists_rank_source_alternative_bound.{0, u} (r + 2) c q t a
      (by omega) hc hq ha1 ha hσ hγ hν
  refine ⟨T, hT, N, hN, ?_⟩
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
