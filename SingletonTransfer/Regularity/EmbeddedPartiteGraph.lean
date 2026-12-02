module

public import SingletonTransfer.Regularity.HostSourceExtension
public import SingletonTransfer.Regularity.ParentCollisionMass
public import SingletonTransfer.Regularity.PolyadClique
public import SingletonTransfer.Hypergraph.CloneDensity

/-!
# Actual embedded partite subgraphs and their deletion counts

The local relations are sent into the original host by its actual vertex
embedding. Distinct assignments remain distinct unordered host edges.
Consequently all deletion counts agree exactly with the sums of the
local relation deletions.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

open scoped BigOperators
open LocalVertices VertexRefinement PartiteComplex

universe u v w

attribute [local instance] Classical.propDecidable

variable {I : Type u} [Fintype I] {V : I → Type v} [∀ i, Fintype (V i)]
  {Host : Type w} [DecidableEq Host] {k : ℕ}

/-- A genuine local partite graph mapped through the actual host embedding. -/
def embeddedPartiteGraph (embed : Sigma V ↪ Host)
    (R : ∀ e : Face k I, Finset (LocalVertices V e.val)) : KGraph k Host where
  edges := (partiteGraph R).edges.image (fun E => E.image embed)
  uniform := by
    intro E hE
    obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hE
    rw [Finset.card_image_of_injective _ embed.injective]
    exact (partiteGraph R).uniform D hD

@[simp] theorem mem_embeddedPartiteGraph (embed : Sigma V ↪ Host)
    (R : ∀ e : Face k I, Finset (LocalVertices V e.val)) (E : Finset Host) :
    E ∈ (embeddedPartiteGraph embed R).edges ↔
      ∃ e : Face k I, ∃ x ∈ R e, (toEdge x).image embed = E := by
  constructor
  · intro hE
    obtain ⟨D, hD, hDE⟩ := Finset.mem_image.mp hE
    obtain ⟨e, x, hx, rfl⟩ := (mem_partiteGraph R D).mp hD
    exact ⟨e, x, hx, hDE⟩
  · rintro ⟨e, x, hx, rfl⟩
    exact Finset.mem_image.mpr ⟨toEdge x, (toEdge_mem_partiteGraph R e x).mpr hx, rfl⟩

/-- Actual vertex injectivity identifies image-edge membership exactly. -/
theorem image_mem_embeddedPartiteGraph (embed : Sigma V ↪ Host)
    (R : ∀ e : Face k I, Finset (LocalVertices V e.val)) (E : Finset (Sigma V)) :
    E.image embed ∈ (embeddedPartiteGraph embed R).edges ↔ E ∈ (partiteGraph R).edges := by
  constructor
  · intro hE
    obtain ⟨D, hD, hDE⟩ := Finset.mem_image.mp hE
    exact Finset.image_injective embed.injective hDE ▸ hD
  · intro hE
    exact Finset.mem_image.mpr ⟨E, hE, rfl⟩

/-- Original local host relations map back into that same original graph. -/
theorem embeddedPartiteGraph_subset (embed : Sigma V ↪ Host) (G : KGraph k Host)
    (R : ∀ e : Face k I, Finset (LocalVertices V e.val))
    (hR : ∀ e, R e ⊆ hostRelation (G.clone embed) e.val) :
    (embeddedPartiteGraph embed R).edges ⊆ G.edges := by
  intro E hE
  obtain ⟨e, x, hx, rfl⟩ := (mem_embeddedPartiteGraph embed R E).mp hE
  exact (KGraph.mem_clone.mp ((mem_hostRelation _ _ _).mp (hR e hx))).2

/-- Pointwise local deletion is exactly unordered partite edge deletion. -/
theorem partiteGraph_sdiff_edges
    (R T : ∀ e : Face k I, Finset (LocalVertices V e.val)) :
    (partiteGraph R).edges \ (partiteGraph T).edges =
      (partiteGraph fun e => R e \ T e).edges := by
  ext E
  constructor
  · intro hE
    obtain ⟨hR, hT⟩ := Finset.mem_sdiff.mp hE
    obtain ⟨e, x, hx, rfl⟩ := (mem_partiteGraph R E).mp hR
    exact (toEdge_mem_partiteGraph _ e x).mpr
      (Finset.mem_sdiff.mpr ⟨hx, fun h => hT ((toEdge_mem_partiteGraph T e x).mpr h)⟩)
  · intro hE
    obtain ⟨e, x, hx, rfl⟩ := (mem_partiteGraph _ E).mp hE
    obtain ⟨hR, hT⟩ := Finset.mem_sdiff.mp hx
    exact Finset.mem_sdiff.mpr ⟨(toEdge_mem_partiteGraph R e x).mpr hR,
      fun h => hT ((toEdge_mem_partiteGraph T e x).mp h)⟩

/-- All local deleted assignments are counted exactly once on the host. -/
theorem card_embeddedPartiteGraph_sdiff (embed : Sigma V ↪ Host)
    (R T : ∀ e : Face k I, Finset (LocalVertices V e.val)) :
    ((embeddedPartiteGraph embed R).edges \ (embeddedPartiteGraph embed T).edges).card =
      ∑ e, (R e \ T e).card := by
  change (((partiteGraph R).edges.image (fun E => E.image embed)) \
    ((partiteGraph T).edges.image (fun E => E.image embed))).card = _
  rw [← Finset.image_sdiff _ _ (Finset.image_injective embed.injective),
    Finset.card_image_of_injective _ (Finset.image_injective embed.injective),
    partiteGraph_sdiff_edges, card_partiteGraph_eq_sum]

end SingletonTransfer.Regularity
