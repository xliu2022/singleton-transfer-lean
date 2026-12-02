module

public import SingletonTransfer.Regularity.PartiteBasic
public import SingletonTransfer.Hypergraph.CliqueTests
public import SingletonTransfer.Regularity.Relative

/-!
# Partite relations and actual clique counts

Local face relations define an actual uniform hypergraph on the disjoint
union of all clusters. Crossing clique assignments correspond exactly to
its unordered cliques with the prescribed cluster support. All cardinality
and relative-density comparisons below use this explicit correspondence.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

universe u v

attribute [local instance] Classical.propDecidable

variable {I : Type u} {V : I → Type v} {r : ℕ}
  [Fintype I] [∀ i, Fintype (V i)]

/-- Build a genuine `r`-graph from crossing face relations, keeping every
vertex in the ambient disjoint union, whether or not it lies in an edge. -/
def partiteGraph (S : ∀ X : Face r I, Finset (LocalVertices V X.val)) :
    KGraph r (Sigma V) where
  edges := Finset.univ.filter fun E =>
    ∃ X : Face r I, ∃ a ∈ S X, LocalVertices.toEdge a = E
  uniform := by
    intro E hE
    obtain ⟨X, a, _, rfl⟩ := (Finset.mem_filter.mp hE).2
    rw [LocalVertices.card_toEdge, X.property]

@[simp] theorem mem_partiteGraph
    (S : ∀ X : Face r I, Finset (LocalVertices V X.val)) (E : Finset (Sigma V)) :
    E ∈ (partiteGraph S).edges ↔
      ∃ X : Face r I, ∃ a ∈ S X, LocalVertices.toEdge a = E := by
  simp only [partiteGraph, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Pulling the actual graph back to any prescribed face recovers precisely
the original local relation, with no additional identifications. -/
@[simp] theorem toEdge_mem_partiteGraph
    (S : ∀ X : Face r I, Finset (LocalVertices V X.val))
    (X : Face r I) (a : LocalVertices V X.val) :
    LocalVertices.toEdge a ∈ (partiteGraph S).edges ↔ a ∈ S X := by
  rw [mem_partiteGraph]
  constructor
  · rintro ⟨Y, b, hb, he⟩
    have hYX : Y = X := by
      apply Subtype.ext
      have h := congrArg clusterSupport he
      simpa only [LocalVertices.support_toEdge] using h
    subst Y
    have hba := LocalVertices.toEdge_injective he
    exact hba ▸ hb
  · exact fun ha => ⟨X, a, ha, rfl⟩

theorem crossing_of_mem_partiteGraph
    (S : ∀ X : Face r I, Finset (LocalVertices V X.val))
    {E : Finset (Sigma V)} (hE : E ∈ (partiteGraph S).edges) : Crossing E := by
  obtain ⟨X, a, _, rfl⟩ := (mem_partiteGraph S E).mp hE
  exact LocalVertices.crossing_toEdge a

theorem partiteGraph_mono
    {S T : ∀ X : Face r I, Finset (LocalVertices V X.val)}
    (hST : ∀ X, S X ⊆ T X) : (partiteGraph S).edges ⊆ (partiteGraph T).edges := by
  intro E hE
  obtain ⟨X, a, ha, rfl⟩ := (mem_partiteGraph S E).mp hE
  exact (toEdge_mem_partiteGraph T X a).mpr (hST X ha)

/-- A crossing assignment passes all lower-face tests exactly when its
actual unordered vertex set is a clique of the partite graph. -/
theorem partiteGraph_isClique_iff
    (S : ∀ X : Face r I, Finset (LocalVertices V X.val))
    (Y : Finset I) (a : LocalVertices V Y) :
    (partiteGraph S).IsClique (LocalVertices.toEdge a) ↔
      a ∈ LocalVertices.cliqueDomain S Y := by
  rw [LocalVertices.mem_cliqueDomain]
  constructor
  · intro ha X hXY
    apply (toEdge_mem_partiteGraph S X _).mp
    apply ha
    · exact LocalVertices.toEdge_restrict_subset hXY a
    · rw [LocalVertices.card_toEdge, X.property]
  · intro ha E hE hcard
    obtain ⟨hXY, heq⟩ := LocalVertices.toEdge_restrict_support a E hE
    have hcross := (LocalVertices.crossing_toEdge a).mono hE
    have hsize : (clusterSupport E).card = r := hcross.card_support.trans hcard
    let X : Face r I := ⟨clusterSupport E, hsize⟩
    have hmem := (toEdge_mem_partiteGraph S X (LocalVertices.restrict hXY a)).mpr
      (ha X hXY)
    simpa only [heq] using hmem

/-- Actual unordered cliques that meet exactly the specified clusters,
with at most one vertex in each cluster. -/
def crossingCliques (L : KGraph r (Sigma V)) (Y : Finset I) : Finset (Finset (Sigma V)) :=
  (L.cliqueGraph Y.card).edges.filter fun E => Crossing E ∧ clusterSupport E = Y

@[simp] theorem mem_crossingCliques (L : KGraph r (Sigma V)) (Y : Finset I)
    (E : Finset (Sigma V)) :
    E ∈ crossingCliques L Y ↔
      L.IsClique E ∧ Crossing E ∧ clusterSupport E = Y := by
  simp only [crossingCliques, Finset.mem_filter, KGraph.mem_cliqueGraph]
  constructor
  · exact fun h => ⟨h.1.2, h.2⟩
  · intro h
    have hc : E.card = Y.card := by rw [← h.2.1.card_support, h.2.2]
    exact ⟨⟨hc, h.1⟩, h.2⟩

@[simp] theorem toEdge_mem_crossingCliques
    (S : ∀ X : Face r I, Finset (LocalVertices V X.val))
    (Y : Finset I) (a : LocalVertices V Y) :
    LocalVertices.toEdge a ∈ crossingCliques (partiteGraph S) Y ↔
      a ∈ LocalVertices.cliqueDomain S Y := by
  simp only [mem_crossingCliques, partiteGraph_isClique_iff,
    LocalVertices.crossing_toEdge, LocalVertices.support_toEdge, and_self, and_true]

/-- The local clique domain and the actual unordered crossing clique set
are related by the explicit injective vertex-set map. -/
theorem image_cliqueDomain
    (S : ∀ X : Face r I, Finset (LocalVertices V X.val)) (Y : Finset I) :
    (LocalVertices.cliqueDomain S Y).image LocalVertices.toEdge =
      crossingCliques (partiteGraph S) Y := by
  ext E
  constructor
  · intro hE
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hE
    exact (toEdge_mem_crossingCliques S Y a).mpr ha
  · intro hE
    have h := (mem_crossingCliques (partiteGraph S) Y E).mp hE
    let C : CrossingSets (V := V) Y := ⟨E, h.2⟩
    have he : LocalVertices.toEdge C.assignment = E := C.toEdge_assignment
    refine Finset.mem_image.mpr ⟨C.assignment, ?_, he⟩
    exact (toEdge_mem_crossingCliques S Y C.assignment).mp (he.symm ▸ hE)

/-- Crossing assignments count each unordered crossing clique exactly once. -/
theorem card_crossingCliques
    (S : ∀ X : Face r I, Finset (LocalVertices V X.val)) (Y : Finset I) :
    (crossingCliques (partiteGraph S) Y).card = (LocalVertices.cliqueDomain S Y).card := by
  rw [← image_cliqueDomain, Finset.card_image_of_injective _ LocalVertices.toEdge_injective]

namespace LocalVertices

omit [Fintype I] [∀ i, Fintype (V i)]

variable {Y : Finset I}

/-- Read the actual edges of a host on a prescribed crossing domain. -/
def hostEdges (G : KGraph Y.card (Sigma V)) (Ω : Finset (LocalVertices V Y)) :
    Finset (LocalVertices V Y) := Ω.filter fun a => toEdge a ∈ G.edges

@[simp] theorem mem_hostEdges (G : KGraph Y.card (Sigma V))
    (Ω : Finset (LocalVertices V Y)) (a : LocalVertices V Y) :
    a ∈ hostEdges G Ω ↔ a ∈ Ω ∧ toEdge a ∈ G.edges := Finset.mem_filter

theorem hostEdges_subset (G : KGraph Y.card (Sigma V))
    (Ω : Finset (LocalVertices V Y)) : hostEdges G Ω ⊆ Ω := Finset.filter_subset _ _

/-- Pullback counts agree with actual host-edge intersections on every
crossing domain, even if the domain is empty. -/
theorem image_hostEdges (G : KGraph Y.card (Sigma V))
    (Ω : Finset (LocalVertices V Y)) :
    (hostEdges G Ω).image toEdge = G.edges ∩ Ω.image toEdge := by
  ext E
  simp only [Finset.mem_image, mem_hostEdges, Finset.mem_inter]
  constructor
  · rintro ⟨a, ⟨ha, hG⟩, rfl⟩
    exact ⟨hG, a, ha, rfl⟩
  · rintro ⟨hG, a, ha, rfl⟩
    exact ⟨a, ⟨ha, hG⟩, rfl⟩

theorem card_hostEdges (G : KGraph Y.card (Sigma V))
    (Ω : Finset (LocalVertices V Y)) :
    (hostEdges G Ω).card = (G.edges ∩ Ω.image toEdge).card := by
  rw [← image_hostEdges, Finset.card_image_of_injective _ toEdge_injective]

/-- Relative density is unchanged on passing between local assignments and
their actual unordered crossing vertex sets. -/
theorem relativeDensity_hostEdges (G : KGraph Y.card (Sigma V))
    (Ω : Finset (LocalVertices V Y)) :
    relativeDensity (hostEdges G Ω) Ω = relativeDensity G.edges (Ω.image toEdge) := by
  rw [relativeDensity, Finset.inter_eq_left.mpr (hostEdges_subset G Ω),
    card_hostEdges, relativeDensity, Finset.card_image_of_injective _ toEdge_injective]

end LocalVertices

end SingletonTransfer.Regularity
