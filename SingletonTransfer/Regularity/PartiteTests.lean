module

public import SingletonTransfer.Regularity.PartiteClique
public import SingletonTransfer.Regularity.CliqueRegular

/-!
# Local and unordered crossing clique-union tests

The local tests are unions of clique domains of actual subrelations of the
lower face relations. Their unordered images are exactly the crossing parts
of unions of cliques of actual lower subgraphs. Both directions are proved.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

universe u v

attribute [local instance] Classical.propDecidable

variable {I : Type u} {V : I → Type v} {r q : ℕ}
  [Fintype I] [∀ i, Fintype (V i)]

/-- Read the crossing face relations of an actual lower graph. -/
def localRelations (L : KGraph r (Sigma V))
    (X : Face r I) : Finset (LocalVertices V X.val) :=
  Finset.univ.filter fun a => LocalVertices.toEdge a ∈ L.edges

omit [Fintype I] in
@[simp] theorem mem_localRelations (L : KGraph r (Sigma V))
    (X : Face r I) (a : LocalVertices V X.val) :
    a ∈ localRelations L X ↔ LocalVertices.toEdge a ∈ L.edges := by
  simp only [localRelations, Finset.mem_filter, Finset.mem_univ, true_and]

@[simp] theorem localRelations_partiteGraph
    (S : ∀ X : Face r I, Finset (LocalVertices V X.val)) :
    localRelations (partiteGraph S) = S := by
  funext X
  ext a
  simp only [mem_localRelations, toEdge_mem_partiteGraph]

/-- Reconstructing a graph from its local relations keeps exactly its
crossing edges and leaves the full ambient vertex type unchanged. -/
theorem partiteGraph_localRelations (L : KGraph r (Sigma V)) :
    (partiteGraph (localRelations L)).edges = L.edges.filter Crossing := by
  ext E
  rw [mem_partiteGraph, Finset.mem_filter]
  constructor
  · rintro ⟨X, a, ha, rfl⟩
    exact ⟨(mem_localRelations L X a).mp ha, LocalVertices.crossing_toEdge a⟩
  · rintro ⟨hL, hc⟩
    let X : Face r I := ⟨clusterSupport E, hc.card_support.trans (L.uniform E hL)⟩
    let C : CrossingSets (V := V) X.val := ⟨E, hc, rfl⟩
    refine ⟨X, C.assignment, ?_, C.toEdge_assignment⟩
    exact (mem_localRelations L X C.assignment).mpr (C.toEdge_assignment.symm ▸ hL)

theorem isClique_localRelations_iff (L : KGraph r (Sigma V))
    (Y : Finset I) (a : LocalVertices V Y) :
    a ∈ LocalVertices.cliqueDomain (localRelations L) Y ↔
      L.IsClique (LocalVertices.toEdge a) := by
  rw [← partiteGraph_isClique_iff]
  constructor
  · intro h E hE hcard
    have he := h E hE hcard
    rw [partiteGraph_localRelations, Finset.mem_filter] at he
    exact he.1
  · intro h E hE hcard
    rw [partiteGraph_localRelations, Finset.mem_filter]
    exact ⟨h E hE hcard, (LocalVertices.crossing_toEdge a).mono hE⟩

theorem localRelations_subset_of_edges_subset
    {L : KGraph r (Sigma V)}
    {S : ∀ X : Face r I, Finset (LocalVertices V X.val)}
    (hL : L.edges ⊆ (partiteGraph S).edges) (X : Face r I) :
    localRelations L X ⊆ S X := by
  intro a ha
  exact (toEdge_mem_partiteGraph S X a).mp (hL ((mem_localRelations L X a).mp ha))

namespace LocalVertices

omit [Fintype I]

/-- The actual local test obtained from `q` lower face-relation systems. -/
def cliqueUnion
    (Q : Fin q → ∀ X : Face r I, Finset (LocalVertices V X.val)) (Y : Finset I) :
    Finset (LocalVertices V Y) := Finset.univ.biUnion fun j => cliqueDomain (Q j) Y

@[simp] theorem mem_cliqueUnion
    (Q : Fin q → ∀ X : Face r I, Finset (LocalVertices V X.val)) (Y : Finset I)
    (a : LocalVertices V Y) :
    a ∈ cliqueUnion Q Y ↔ ∃ j, a ∈ cliqueDomain (Q j) Y := by
  simp only [cliqueUnion, Finset.mem_biUnion, Finset.mem_univ, true_and]

/-- The local clique-union tests inside a fixed lower relation system. -/
def IsCliqueUnion
    (S : ∀ X : Face r I, Finset (LocalVertices V X.val))
    (Y : Finset I) (q : ℕ) (B : Finset (LocalVertices V Y)) : Prop :=
  ∃ Q : Fin q → ∀ X : Face r I, Finset (LocalVertices V X.val),
    (∀ j X, Q j X ⊆ S X) ∧ cliqueUnion Q Y = B

theorem IsCliqueUnion.subset
    {S : ∀ X : Face r I, Finset (LocalVertices V X.val)}
    {Y : Finset I} {B : Finset (LocalVertices V Y)}
    (hB : IsCliqueUnion S Y q B) : B ⊆ cliqueDomain S Y := by
  obtain ⟨Q, hQ, rfl⟩ := hB
  intro a ha
  obtain ⟨j, hj⟩ := (mem_cliqueUnion Q Y a).mp ha
  exact cliqueDomain_mono (hQ j) Y hj

end LocalVertices

/-- The crossing portion of a union of actual lower-subgraph clique sets. -/
def crossingCliqueUnion (Q : Fin q → KGraph r (Sigma V)) (Y : Finset I) :
    Finset (Finset (Sigma V)) :=
  (KGraph.cliqueUnion Q Y.card).filter fun E => Crossing E ∧ clusterSupport E = Y

@[simp] theorem mem_crossingCliqueUnion (Q : Fin q → KGraph r (Sigma V))
    (Y : Finset I) (E : Finset (Sigma V)) :
    E ∈ crossingCliqueUnion Q Y ↔ ∃ j, E ∈ crossingCliques (Q j) Y := by
  simp only [crossingCliqueUnion, Finset.mem_filter, KGraph.mem_cliqueUnion,
    crossingCliques, Finset.mem_filter]
  exact exists_and_right.symm

theorem image_localCliqueUnion
    (Q : Fin q → ∀ X : Face r I, Finset (LocalVertices V X.val)) (Y : Finset I) :
    (LocalVertices.cliqueUnion Q Y).image LocalVertices.toEdge =
      crossingCliqueUnion (fun j => partiteGraph (Q j)) Y := by
  ext E
  simp only [Finset.mem_image, LocalVertices.mem_cliqueUnion, mem_crossingCliqueUnion]
  constructor
  · rintro ⟨a, ⟨j, ha⟩, rfl⟩
    exact ⟨j, (toEdge_mem_crossingCliques (Q j) Y a).mpr ha⟩
  · rintro ⟨j, hE⟩
    rw [← image_cliqueDomain] at hE
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hE
    exact ⟨a, ⟨j, ha⟩, rfl⟩

theorem image_localRelations_cliqueUnion (Q : Fin q → KGraph r (Sigma V))
    (Y : Finset I) :
    (LocalVertices.cliqueUnion (fun j => localRelations (Q j)) Y).image
        LocalVertices.toEdge = crossingCliqueUnion Q Y := by
  ext E
  simp only [Finset.mem_image, LocalVertices.mem_cliqueUnion, mem_crossingCliqueUnion]
  constructor
  · rintro ⟨a, ⟨j, ha⟩, rfl⟩
    exact ⟨j, (mem_crossingCliques (Q j) Y _).mpr
      ⟨(isClique_localRelations_iff (Q j) Y a).mp ha,
        LocalVertices.crossing_toEdge a, LocalVertices.support_toEdge a⟩⟩
  · rintro ⟨j, hE⟩
    obtain ⟨hclique, hcross, hsupp⟩ := (mem_crossingCliques (Q j) Y E).mp hE
    let C : CrossingSets (V := V) Y := ⟨E, hcross, hsupp⟩
    refine ⟨C.assignment, ⟨j, ?_⟩, C.toEdge_assignment⟩
    exact (isClique_localRelations_iff (Q j) Y C.assignment).mpr
      (C.toEdge_assignment.symm ▸ hclique)

/-- An unordered test made from crossing parts of `q` actual lower subgraphs. -/
def IsCrossingCliqueUnion (L : KGraph r (Sigma V)) (Y : Finset I) (q : ℕ)
    (B : Finset (Finset (Sigma V))) : Prop :=
  ∃ Q : Fin q → KGraph r (Sigma V),
    (∀ j, (Q j).edges ⊆ L.edges) ∧ crossingCliqueUnion Q Y = B

/-- The local and actual unordered crossing test families coincide under
the explicit injective map, in both directions. -/
theorem isCliqueUnion_iff_image
    (S : ∀ X : Face r I, Finset (LocalVertices V X.val))
    (Y : Finset I) (q : ℕ) (B : Finset (LocalVertices V Y)) :
    LocalVertices.IsCliqueUnion S Y q B ↔
      IsCrossingCliqueUnion (partiteGraph S) Y q (B.image LocalVertices.toEdge) := by
  constructor
  · rintro ⟨Q, hQ, rfl⟩
    exact ⟨fun j => partiteGraph (Q j), fun j => partiteGraph_mono (hQ j),
      (image_localCliqueUnion Q Y).symm⟩
  · rintro ⟨Q, hQ, he⟩
    refine ⟨fun j => localRelations (Q j),
      fun j => localRelations_subset_of_edges_subset (hQ j), ?_⟩
    apply Finset.image_injective LocalVertices.toEdge_injective
    rw [image_localRelations_cliqueUnion, he]

end SingletonTransfer.Regularity
