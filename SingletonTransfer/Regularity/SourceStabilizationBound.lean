module

public import SingletonTransfer.Regularity.HostRankSourceStabilization

/-! A named, exact forward-complexity contract for original-host source
stabilization. Terminal class-order cutoffs remain after the forward bound. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Regularity.RankHostGeometry

open ComplexPartition VertexRefinement
universe u
attribute [local instance] Classical.propDecidable

/-- The full actual-host conclusion with a displayed complexity bound. -/
def SourceStabilizationBound (r c m t₀ : ℕ) (a : ℕ → ℕ)
    (q : (ℕ → ℕ) → ℕ → ℕ) (δ : (ℕ → ℕ) → ℕ → ℕ → ℝ)
    (γ : (ℕ → ℕ) → ℕ → ℝ) (ν ρ : ℝ) (U : ℕ) : Prop :=
  ∀ K : (ℕ → ℕ) → ℕ → ℕ, ∀ d : ℕ, 0 < d →
    ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
      ∀ (I : Type) [Fintype I] [LinearOrder I], Fintype.card I = m →
        ∀ (V : I → Type u) [∀ i, Fintype (V i)],
          (∀ i, Fintype.card (V i) = n) →
          ∀ (P₀ : Labeling V 1 a) (H : Finset (Sigma V) → Fin c),
            ∃ (S : RankHostGeometry.{u,u} r (Sigma V))
              (τ : S.Index → I) (ι : ∀ j, S.Vertex j ↪ V (τ j)),
              vertexMap τ ι = S.embedding ∧ Function.Injective (vertexMap τ ι) ∧
              max m t₀ ≤ Fintype.card S.Index ∧ S.complexity ≤ U ∧
              S.Good (q S.alphabet (Fintype.card S.Index))
                (δ S.alphabet (Fintype.card S.Index)) (1/2) ∧
              S.CapturesRoot (fun x : Sigma V => P₀.unaryColour x.1 x.2) ∧
              S.DiscardBudget ρ ∧ d ∣ S.order ∧
              K S.alphabet (Fintype.card S.Index) ≤ S.order ∧
              S.SourceSuccess H (q S.alphabet (Fintype.card S.Index))
                (γ S.alphabet (Fintype.card S.Index)) ν

theorem exists_sourceStabilizationBound_of_construction
    {r : ℕ} (ih : HostHierarchyConstruction.{u} r)
    (c m t₀ : ℕ) (a : ℕ → ℕ) (hc : 0 < c) (hm : 0 < m)
    (q : (ℕ → ℕ) → ℕ → ℕ) (hq : ∀ b t, 0 < q b t)
    (δ : (ℕ → ℕ) → ℕ → ℕ → ℝ) (hδ : ∀ b t j, 0 < δ b t j)
    (γ : (ℕ → ℕ) → ℕ → ℝ) (hγ : ∀ b t, 0 < γ b t)
    {ν ρ : ℝ} (hν : 0 < ν) (hρ : 0 < ρ) :
    ∃ U : ℕ, 0 < U ∧ SourceStabilizationBound.{u} r c m t₀ a q δ γ ν ρ U :=
  exists_host_rank_source_stabilization_of_construction ih c m t₀ a hc hm
    q hq δ hδ γ hγ hν hρ

end SingletonTransfer.Regularity.RankHostGeometry
