module

public import SingletonTransfer.Regularity.RankCleanedRelations
public import SingletonTransfer.Regularity.RetainedCrossingGraph
public import SingletonTransfer.Regularity.RankHostGeometrySourceAlternative
public import SingletonTransfer.Regularity.OriginalHostTripleDensity

/-!
# Actual original-host edge budget for all-rank cleaning

The cleaned graph is a genuine subgraph of the supplied original graph.
Original crossing edges lost outside the retained geometry are charged to
discarded vertices; the remaining loss is exactly the sum of the local
regularity and low-density deletions. Its whole bound uses the original
host order and is independent of every hierarchy alphabet.
-/

@[expose] public section

noncomputable section


namespace SingletonTransfer.Regularity

open scoped BigOperators
open ComplexPartition PartiteComplex LocalVertices FacePartition VertexRefinement

universe u v w

attribute [local instance] Classical.propDecidable

namespace VertexRefinement

variable {Host : Type u} [Fintype Host] {k : ℕ}

/-- A true vertex discard budget controls the number of incident original
edges, in unnormalized original-host units. -/
theorem card_edges_meeting_discard_le
    (G : KGraph k Host) (D : Finset Host) (hk : 0 < k) (hN : 0 < Fintype.card Host)
    {ρ : ℝ} (hD : (D.card : ℝ) ≤ ρ * Fintype.card Host) :
    ((G.edges.filter fun E => ∃ v ∈ E, v ∈ D).card : ℝ) ≤
      (k : ℝ) * ρ * (Fintype.card Host : ℝ) ^ k := by
  have hnorm := normalized_card_edges_meeting_le hk hN G D
  have hratio : (D.card : ℝ) / Fintype.card Host ≤ ρ :=
    (div_le_iff₀ (Nat.cast_pos.mpr hN)).mpr hD
  have hnorm' := hnorm.trans (mul_le_mul_of_nonneg_left hratio (Nat.cast_nonneg k))
  have hbound := (div_le_iff₀ (pow_pos (Nat.cast_pos.mpr hN) k)).mp hnorm'
  have hfactor : (1 : ℝ) ≤ k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hfirst := mul_le_mul_of_nonneg_right hfactor
    (Nat.cast_nonneg (G.edges.filter fun E => ∃ v ∈ E, v ∈ D).card)
  have hfirst' : ((G.edges.filter fun E => ∃ v ∈ E, v ∈ D).card : ℝ) ≤
      (k.factorial : ℝ) * (G.edges.filter fun E => ∃ v ∈ E, v ∈ D).card := by
    simpa only [one_mul] using hfirst
  exact hfirst'.trans hbound

end VertexRefinement

namespace RankHostGeometry

variable {r : ℕ} {Host : Type v} [Fintype Host] [DecidableEq Host]

/-- The actual original graph remaining after full-profile cleaning. -/
def cleanedGraph (S : RankHostGeometry.{u, v} r Host) [DecidableEq (Sigma S.Vertex)]
    (G : KGraph (r + 2) Host)
    (q : ℕ) (ε τ : ℝ) : KGraph (r + 2) Host :=
  embeddedPartiteGraph S.embedding
    (S.hierarchy.cleanedHostRelations (k := r + 2) (G.clone S.embedding) q ε τ)

omit [Fintype Host] in
/-- Cleaning deletes only edges of the original host. -/
theorem cleanedGraph_subset (S : RankHostGeometry.{u, v} r Host)
    [DecidableEq (Sigma S.Vertex)]
    (G : KGraph (r + 2) Host) (q : ℕ) (ε τ : ℝ) :
    (S.cleanedGraph G q ε τ).edges ⊆ G.edges := by
  intro E hE
  simp only [cleanedGraph, embeddedPartiteGraph, Finset.mem_image, mem_partiteGraph] at hE
  obtain ⟨D, ⟨e, x, hx, rfl⟩, rfl⟩ := hE
  simp only [Labeling.cleanedHostRelations, mem_cleanCellAssignments,
    mem_hostRelation, KGraph.mem_clone] at hx
  exact hx.1.2

omit [DecidableEq Host] in
/-- The actual total fine crossing volume is at most the original tuple
volume. This requires no lower estimate and loses no complexity factor. -/
theorem crossing_volume_le_host_pow (S : RankHostGeometry.{u, v} r Host) :
    (Fintype.card (Face (r + 2) S.Index) : ℝ) * (S.order : ℝ) ^ (r + 2) ≤
      (Fintype.card Host : ℝ) ^ (r + 2) := by
  have hindex : Fintype.card (Face (r + 2) S.Index) ≤
      (Fintype.card S.Index) ^ (r + 2) := by
    rw [Face.card]
    exact Nat.choose_le_pow _ _
  have hretained : Fintype.card S.Index * S.order ≤ Fintype.card Host := by
    rw [← S.total_card]
    exact Fintype.card_le_of_injective S.embedding S.embedding.injective
  have hnat : Fintype.card (Face (r + 2) S.Index) * S.order ^ (r + 2) ≤
      Fintype.card Host ^ (r + 2) := by
    calc
      _ ≤ (Fintype.card S.Index) ^ (r + 2) * S.order ^ (r + 2) :=
        Nat.mul_le_mul_right _ hindex
      _ = (Fintype.card S.Index * S.order) ^ (r + 2) := (Nat.mul_pow _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_left hretained (r + 2)
  exact_mod_cast hnat

variable {I : Type v} [Fintype I] {V : I → Type v} [∀ i, Fintype (V i)]

/-- Successful source repair controls all actual deleted original edges
once retained classes respect the initial parts. -/
theorem card_removed_cleanedGraph_le
    (S : RankHostGeometry.{u, v} r (Sigma V))
    [DecidableEq (Sigma S.Vertex)]
    (parent : S.Index → I) (hparent : ∀ x, (S.embedding x).fst = parent x.fst)
    (G : KGraph (r + 2) (Sigma V)) (hcross : ∀ E ∈ G.edges, Crossing E)
    {q : ℕ} {γ ν ε θ τ ρ : ℝ}
    (hs : S.SourceSuccess (OriginalHost.edgeColour G) q γ ν)
    (hdiscard : S.DiscardBudget ρ) (hν : 0 ≤ ν)
    (hγε : γ ≤ ε) (hε : 0 < ε) (hθ : 0 < θ)
    (hbudget : γ + θ + θ / ε ≤ ε) (hτ : 0 ≤ τ) :
    ((G.edges \ (S.cleanedGraph G q ε τ).edges).card : ℝ) ≤
      ((r + 2 : ℕ) * ρ + τ + ν / θ) * (Fintype.card (Sigma V) : ℝ) ^ (r + 2) := by
  let : ∀ j, Nonempty (S.Vertex j) := fun j =>
    Fintype.card_pos_iff.mp (by rw [S.class_card j]; exact S.order_pos)
  let f := S.rankSource (OriginalHost.edgeColour G)
  have hf (e : Face (r + 2) S.Index) :
      labelCell (f e) 1 = hostRelation (G.clone S.embedding) e.val := by
    ext x
    simp only [mem_labelCell, f, rankSource, hostFaceSource, OriginalHost.edgeColour_eq_one,
      mem_hostRelation, KGraph.mem_clone, card_toEdge, e.property, true_and]
  have hlocal := hs.total_cleanedHost_loss_le (k := r + 2) S.hierarchy f 1 (G.clone S.embedding)
    hf S.class_card hγε hε hθ hbudget hτ
  have hvolume := mul_le_mul_of_nonneg_left S.crossing_volume_le_host_pow
    (add_nonneg hτ (div_nonneg hν hθ.le))
  have hlocal' : (∑ e : Face (r + 2) S.Index,
      ((hostRelation (G.clone S.embedding) e.val \
        S.hierarchy.cleanedHostRelations (k := r + 2) (G.clone S.embedding) q ε τ e).card : ℝ)) ≤
      (τ + ν / θ) * (Fintype.card (Sigma V) : ℝ) ^ (r + 2) :=
    hlocal.trans (by simpa only [mul_assoc] using hvolume)
  have hdeleted := card_removed_embeddedPartiteGraph_le S.embedding parent hparent
    G hcross (S.hierarchy.cleanedHostRelations (k := r + 2) (G.clone S.embedding) q ε τ)
  have hvertices := card_edges_meeting_discard_le G (embeddingDiscard S.embedding)
    (by omega : 0 < r + 2) S.host_card_pos hdiscard
  have hvertices' : ((G.edges.filter fun E => ∃ v ∈ E, v ∈ embeddingDiscard S.embedding).card : ℝ) ≤
      ((r + 2 : ℕ) : ℝ) * ρ * (Fintype.card (Sigma V) : ℝ) ^ (r + 2) := by
    convert hvertices using 1
    congr 2
    ext E
    simp only [Finset.mem_filter, mem_embeddingDiscard]
  have htotal : ((G.edges \ (S.cleanedGraph G q ε τ).edges).card : ℝ) ≤
      ((r + 2 : ℕ) : ℝ) * ρ * (Fintype.card (Sigma V) : ℝ) ^ (r + 2) +
        (τ + ν / θ) * (Fintype.card (Sigma V) : ℝ) ^ (r + 2) :=
    hdeleted.trans (add_le_add hvertices' hlocal')
  calc
    _ ≤ _ := htotal
    _ = _ := by ring

end RankHostGeometry
end SingletonTransfer.Regularity
