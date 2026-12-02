module

public import SingletonTransfer.Regularity.PartiteEmbedding
public import SingletonTransfer.Regularity.ComplexCounting

/-!
# Actual host embeddings from regular partite complexes

The relative regularity assumptions give the product count. A positive
product after the complete additive error budget gives a full assignment,
which is converted into an actual injective host embedding. Every source
vertex is retained, including vertices outside all source edges.

The explicit error condition depends on the product of the local densities;
no stronger separation of the top and lower parameter choices is asserted.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.PartiteComplex

open scoped BigOperators
open LocalVertices

universe u v w

attribute [local instance] Classical.propDecidable

variable {k : ℕ} {I : Type u} [LinearOrder I] [Fintype I]

section Identity

variable {V : I → Type v} [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
  [DecidableEq (Sigma V)]

/-- Regularity on every actual lower domain, together with the explicit
product-error gap, gives an actual embedding over the identity cluster map. -/
theorem exists_embedding_of_regular_complex (F : KGraph k I) (G : KGraph k (Sigma V))
    (R : ∀ X : Finset I, Finset (LocalVertices V X))
    (H : Finset (Finset I)) (d δ : Finset I → ℝ)
    (hFH : F.edges ⊆ H)
    (hhost : ∀ e ∈ F.edges, ∀ a ∈ R e, toEdge a ∈ G.edges)
    (hpos : ∀ X ∈ H, 0 < X.card) (hclosed : DownClosed H)
    (hd : ∀ X ∈ H, d X ∈ Set.Icc (0 : ℝ) 1)
    (hδ : ∀ X ∈ H, 0 ≤ δ X)
    (hreg : ∀ X ∈ H, RegularOn (R X) (lowerDomain R X)
      (FacePartition.FaceTest 1 (⟨X, rfl⟩ : Face X.card I)) (d X) (δ X))
    (hgap : (∑ X ∈ H, δ X) < ∏ X ∈ H, d X) :
    ∃ f : KGraph.Embedding F G, ∀ i, (f i).fst = i :=
  exists_embedding_of_globalDomain_nonempty F G R H hFH hhost
    (globalDomain_nonempty_of_error_lt_product R H d δ hpos hclosed hd hδ hreg hgap)

/-- The actual embedding theorem also permits exact zero-discrepancy layers. -/
theorem exists_embedding_of_discrepancy_complex (F : KGraph k I)
    (G : KGraph k (Sigma V))
    (R : ∀ X : Finset I, Finset (LocalVertices V X))
    (H : Finset (Finset I)) (d δ : Finset I → ℝ)
    (hFH : F.edges ⊆ H)
    (hhost : ∀ e ∈ F.edges, ∀ a ∈ R e, toEdge a ∈ G.edges)
    (hpos : ∀ X ∈ H, 0 < X.card) (hclosed : DownClosed H)
    (hd : ∀ X ∈ H, d X ∈ Set.Icc (0 : ℝ) 1)
    (hδ : ∀ X ∈ H, 0 ≤ δ X)
    (hdisc : ∀ X ∈ H, DiscrepancyOn (R X) (lowerDomain R X)
      (FacePartition.FaceTest 1 (⟨X, rfl⟩ : Face X.card I)) (d X) (δ X))
    (hgap : (∑ X ∈ H, δ X) < ∏ X ∈ H, d X) :
    ∃ f : KGraph.Embedding F G, ∀ i, (f i).fst = i :=
  exists_embedding_of_globalDomain_nonempty F G R H hFH hhost
    (globalDomain_nonempty_of_discrepancy_error_lt_product
      R H d δ hpos hclosed hd hδ hdisc hgap)

end Identity

section Reindex

variable {J : Type w} {V : J → Type v} [DecidableEq (Sigma V)]

/-- A regular complex on the selected clusters gives an actual embedding
over any prescribed injective index map. -/
theorem exists_indexed_embedding_of_regular_complex (F : KGraph k I)
    (G : KGraph k (Sigma V)) (φ : I ↪ J)
    [∀ i, Fintype (V (φ i))] [∀ i, Nonempty (V (φ i))]
    (R : ∀ X : Finset I, Finset (LocalVertices (fun i => V (φ i)) X))
    (H : Finset (Finset I)) (d δ : Finset I → ℝ)
    (hFH : F.edges ⊆ H)
    (hhost : ∀ e ∈ F.edges, ∀ a ∈ R e,
      (toEdge a).image (clusterEmbedding φ) ∈ G.edges)
    (hpos : ∀ X ∈ H, 0 < X.card) (hclosed : DownClosed H)
    (hd : ∀ X ∈ H, d X ∈ Set.Icc (0 : ℝ) 1)
    (hδ : ∀ X ∈ H, 0 ≤ δ X)
    (hreg : ∀ X ∈ H, RegularOn (R X) (lowerDomain R X)
      (FacePartition.FaceTest 1 (⟨X, rfl⟩ : Face X.card I)) (d X) (δ X))
    (hgap : (∑ X ∈ H, δ X) < ∏ X ∈ H, d X) :
    ∃ f : KGraph.Embedding F G, ∀ i, (f i).fst = φ i :=
  exists_indexed_embedding_of_globalDomain_nonempty F G φ R H hFH hhost
    (globalDomain_nonempty_of_error_lt_product R H d δ hpos hclosed hd hδ hreg hgap)

/-- The selected-cluster embedding also allows exact discrepancy layers. -/
theorem exists_indexed_embedding_of_discrepancy_complex (F : KGraph k I)
    (G : KGraph k (Sigma V)) (φ : I ↪ J)
    [∀ i, Fintype (V (φ i))] [∀ i, Nonempty (V (φ i))]
    (R : ∀ X : Finset I, Finset (LocalVertices (fun i => V (φ i)) X))
    (H : Finset (Finset I)) (d δ : Finset I → ℝ)
    (hFH : F.edges ⊆ H)
    (hhost : ∀ e ∈ F.edges, ∀ a ∈ R e,
      (toEdge a).image (clusterEmbedding φ) ∈ G.edges)
    (hpos : ∀ X ∈ H, 0 < X.card) (hclosed : DownClosed H)
    (hd : ∀ X ∈ H, d X ∈ Set.Icc (0 : ℝ) 1)
    (hδ : ∀ X ∈ H, 0 ≤ δ X)
    (hdisc : ∀ X ∈ H, DiscrepancyOn (R X) (lowerDomain R X)
      (FacePartition.FaceTest 1 (⟨X, rfl⟩ : Face X.card I)) (d X) (δ X))
    (hgap : (∑ X ∈ H, δ X) < ∏ X ∈ H, d X) :
    ∃ f : KGraph.Embedding F G, ∀ i, (f i).fst = φ i :=
  exists_indexed_embedding_of_globalDomain_nonempty F G φ R H hFH hhost
    (globalDomain_nonempty_of_discrepancy_error_lt_product
      R H d δ hpos hclosed hd hδ hdisc hgap)

end Reindex

end SingletonTransfer.Regularity.PartiteComplex
