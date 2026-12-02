module

public import SingletonTransfer.Regularity.HostHierarchyConstruction

/-! The actual host hierarchy contract at a displayed forward complexity. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Regularity
open ComplexPartition VertexRefinement
universe u
attribute [local instance] Classical.propDecidable

def HostHierarchyConstructionBound (r c m t₀ : ℕ) (a : ℕ → ℕ) (ν ρ : ℝ)
    (q : (ℕ → ℕ) → ℕ → ℕ) (δ : (ℕ → ℕ) → ℕ → ℕ → ℝ)
    (σ : (ℕ → ℕ) → ℕ → ℝ) (U : ℕ) : Prop :=
∀ K : (ℕ → ℕ) → ℕ → ℕ, ∀ d : ℕ, 0 < d →
  ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
    ∀ (I : Type) [Fintype I] [LinearOrder I], Fintype.card I = m →
      ∀ (V : I → Type u) [∀ i, Fintype (V i)],
        (∀ i, Fintype.card (V i) = n) →
        ∀ (P₀ : Labeling V 1 a) (H : Finset (Sigma V) → Fin c),
          ∃ (S : RankHostGeometry.{u, u} r (Sigma V))
            (τ : S.Index → I) (ι : ∀ j, S.Vertex j ↪ V (τ j)),
            vertexMap τ ι = S.embedding ∧
            Function.Injective (vertexMap τ ι) ∧
            max m t₀ ≤ Fintype.card S.Index ∧ S.complexity ≤ U ∧
            S.Good (q S.alphabet (Fintype.card S.Index))
              (δ S.alphabet (Fintype.card S.Index))
              (σ S.alphabet (Fintype.card S.Index)) ∧
            S.CapturesRoot (fun x : Sigma V => P₀.unaryColour x.1 x.2) ∧
            S.DiscardBudget ρ ∧ d ∣ S.order ∧
            K S.alphabet (Fintype.card S.Index) ≤ S.order ∧
            S.DecodedSourceApproximation H ν
end SingletonTransfer.Regularity
