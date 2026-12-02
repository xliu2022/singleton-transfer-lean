module

public import SingletonTransfer.Regularity.RankHostGeometry
public import SingletonTransfer.Regularity.FullProfileSourceDecoder
public import SingletonTransfer.Regularity.UnaryHierarchyBase

/-!
# The actual host construction used in the induction over all ranks

This named induction proposition requires an actual regular, equitable
and balanced hierarchy with an actual decoded source on the original
host. Complexity is bounded before the requested final class order and
divisor. Every error schedule sees the entire normalized alphabet and
the actual final number of classes. All child classes have real parent
embeddings; no oracle or numerical certificate replaces the geometry.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.RankHostGeometry

open ComplexPartition VertexRefinement WeightedKernel

universe u v

attribute [local instance] Classical.propDecidable

variable {r : ℕ} {Host : Type v} [Fintype Host] [DecidableEq Host]

/-- The source is decoded from the same actual full hierarchy profile.
Outside its represented assignments the original source stays unchanged. -/
def DecodedSourceApproximation (S : RankHostGeometry.{u, v} r Host) {c : ℕ}
    (H : Finset Host → Fin c) (ν : ℝ) : Prop :=
  ∃ (decode : ∀ e : Face (r + 1) S.Index,
      Profile e.val (r + 1) S.alphabet → Fin c)
    (H' : Finset Host → Fin c),
    (∀ (e : Face (r + 1) S.Index) (x : LocalVertices S.Vertex e.val),
      H' ((LocalVertices.toEdge x).image S.embedding) =
        decode e (ofAssignment (S.hierarchy.restrict e.val) x)) ∧
    (∀ E, (¬ ∃ x : Σ e : Face (r + 1) S.Index, LocalVertices S.Vertex e.val,
      embeddedAssignmentEdge S.embedding x = E) → H' E = H E) ∧
    mass (hostEdgeWeight (r + 1)) (changedLabels H H') ≤ ν

/-- Enlarging the source budget preserves the same actual approximation. -/
theorem DecodedSourceApproximation.mono
    {S : RankHostGeometry.{u, v} r Host} {c : ℕ} {H : Finset Host → Fin c}
    {ν μ : ℝ} (h : S.DecodedSourceApproximation H ν) (hνμ : ν ≤ μ) :
    S.DecodedSourceApproximation H μ := by
  obtain ⟨decode, H', hdecode, hout, hedit⟩ := h
  exact ⟨decode, H', hdecode, hout, hedit.trans hνμ⟩

end RankHostGeometry

open ComplexPartition VertexRefinement

universe u

attribute [local instance] Classical.propDecidable

/-- The uniform numerical constructor at hierarchy rank r+1. The initial
class count may be any positive number, and an arbitrary final class
count floor is allowed before choosing the common complexity bound. -/
def HostHierarchyConstruction (r : ℕ) : Prop :=
  ∀ (c m t₀ : ℕ) (a : ℕ → ℕ), 0 < c → 0 < m →
    ∀ ν ρ : ℝ, 0 < ν → 0 < ρ →
      ∀ q : (ℕ → ℕ) → ℕ → ℕ, (∀ b t, 0 < q b t) →
        ∀ δ : (ℕ → ℕ) → ℕ → ℕ → ℝ, (∀ b t j, 0 < δ b t j) →
          ∀ σ : (ℕ → ℕ) → ℕ → ℝ, (∀ b t, 0 < σ b t ∧ σ b t < 1) →
            ∃ U : ℕ, 0 < U ∧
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
