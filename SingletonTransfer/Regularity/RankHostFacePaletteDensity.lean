module

public import SingletonTransfer.Regularity.HierarchyFaceSourceDensity
public import SingletonTransfer.Regularity.CofaceWeightTransfer
public import SingletonTransfer.Palette.HigherFaceProbabilityBounds

/-! # Original-source face palettes and their actual host-density losses -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.RankHostGeometry

open ComplexPartition LocalVertices PartiteComplex FacePartition
open WeightedKernel Reduced.Sampling
open scoped BigOperators

universe u v

attribute [local instance] Classical.propDecidable

variable {r : ℕ} {Host : Type v} [Fintype Host] [DecidableEq Host]

def originalFacePalette (S : RankHostGeometry.{u, v} r Host)
    (G : KGraph (r + 2) Host) (q : ℕ) (ε τ : ℝ) :
    FacePalette (r + 2) S.Index (faceAlphabet r S.alphabet) :=
  hierarchyFacePalette S.hierarchy (G.clone S.embedding) q ε τ

def sourceBadProfileFraction (S : RankHostGeometry.{u, v} r Host)
    (G : KGraph (r + 2) Host) (q : ℕ) (ε : ℝ) (e : Face (r + 2) S.Index) : ℝ :=
  ProfileMass.fraction (sourceIrregularProfiles S.hierarchy
    (S.rankSource (OriginalHost.edgeColour G)) q ε e)

omit [Fintype Host] in
theorem sourceBadProfileFraction_nonneg (S : RankHostGeometry.{u, v} r Host)
    (G : KGraph (r + 2) Host) (q : ℕ) (ε : ℝ) (e : Face (r + 2) S.Index) :
    0 ≤ S.sourceBadProfileFraction G q ε e := ProfileMass.fraction_nonneg _

omit [Fintype Host] in
theorem originalFacePalette_probability_mem (S : RankHostGeometry.{u, v} r Host)
    (G : KGraph (r + 2) Host) (q : ℕ) (ε τ : ℝ) (X : Finset S.Index) :
    (S.originalFacePalette G q ε τ).setProbability
      (fun J => uniformWeight (faceAlphabet r S.alphabet J)) X ∈ Set.Icc (0 : ℝ) 1 := by
  let : ∀ J : ProperFace (r + 2) S.Index, Nonempty (faceAlphabet r S.alphabet J) :=
    fun J => ⟨⟨0, S.alphabet_pos_all J.val.card⟩⟩
  exact (S.originalFacePalette G q ε τ).setProbability_mem _
    (fun _ => isProbabilityWeight_uniformWeight) X

omit [Fintype Host] in
theorem originalFacePalette_density_loss (S : RankHostGeometry.{u, v} r Host)
    (G : KGraph (r + 2) Host) (q : ℕ) (ε τ : ℝ) {σ : ℝ}
    (hσ0 : 0 ≤ σ) (hσ : σ < 1) (hτ : 0 ≤ τ)
    (hbalance : BalancedProfiles S.hierarchy σ) (e : Face (r + 2) S.Index) :
    S.crossingDensity G e.val ≤
      (S.originalFacePalette G q ε τ).setProbability
        (fun J => uniformWeight (faceAlphabet r S.alphabet J)) e.val + σ + τ +
      (1 + σ) * S.sourceBadProfileFraction G q ε e := by
  let : ∀ i, Nonempty (S.Vertex i) := fun i => Fintype.card_pos_iff.mp
    (by rw [S.class_card]; exact S.order_pos)
  have h := originalHost_facePalette_density_loss S.hierarchy S.alphabet_one
    (fun j _ => S.alphabet_pos_all j) G S.embedding q ε τ hσ0 hσ hτ hbalance e
  have hrel : hostRelation (G.clone S.embedding) e.val =
      Finset.univ.filter (fun x : LocalVertices S.Vertex e.val =>
        (toEdge x).image S.embedding ∈ G.edges) := by
    ext x
    simp only [mem_hostRelation, KGraph.mem_clone, card_toEdge, e.property,
      Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hrel, LocalVertices.card_eq_pow S.class_card, e.property, Nat.cast_pow] at h
  rw [FacePalette.setProbability_face]
  exact h

omit [Fintype Host] in
theorem sourceBadProfileFraction_total (S : RankHostGeometry.{u, v} r Host)
    (G : KGraph (r + 2) Host) (q : ℕ) {γ ν ε θ σ : ℝ}
    (hs : S.SourceSuccess (OriginalHost.edgeColour G) q γ ν)
    (hbalance : BalancedProfiles S.hierarchy σ) (hσ : σ < 1)
    (hγε : γ ≤ ε) (hε : 0 < ε) (hθ : 0 < θ)
    (hbudget : γ + θ + θ / ε ≤ ε) :
    (∑ e, S.sourceBadProfileFraction G q ε e) ≤
      (ν / (θ * (1 - σ))) * Fintype.card (Face (r + 2) S.Index) := by
  let : ∀ i, Nonempty (S.Vertex i) := fun i => Fintype.card_pos_iff.mp
    (by rw [S.class_card]; exact S.order_pos)
  exact ComplexPartition.RankSourceSuccess.total_original_bad_profile_fraction_le
    (k := r + 2) (c := 2) (q := q) (n := S.order) S.hierarchy
    (S.rankSource (OriginalHost.edgeColour G)) hs hbalance hσ
    (fun j _ => S.alphabet_pos_all j) S.order_pos S.class_card hγε hε hθ hbudget

end SingletonTransfer.Regularity.RankHostGeometry
