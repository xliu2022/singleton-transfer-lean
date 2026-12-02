module

public import SingletonTransfer.Regularity.PartiteTests

/-!
# Exact transport of relative regularity through crossing assignments

Local crossing tests and their actual unordered vertex sets have equal
cardinality. The host-edge intersections agree under the same injective map.
Consequently the regularity condition transfers with exactly the same density
and error parameters, for the concrete clique-union test families.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

universe u v

attribute [local instance] Classical.propDecidable

variable {I : Type u} {V : I → Type v} {r q : ℕ}

namespace LocalVertices

variable {Y : Finset I}

theorem hostEdges_inter (G : KGraph Y.card (Sigma V))
    {Ω B : Finset (LocalVertices V Y)} (hB : B ⊆ Ω) :
    hostEdges G Ω ∩ B = hostEdges G B := by
  ext a
  simp only [Finset.mem_inter, mem_hostEdges]
  exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hB h.1, h.2⟩, h.1⟩⟩

/-- Restricting the local host relation to a smaller test preserves its
actual unordered relative density. -/
theorem relativeDensity_hostEdges_subset (G : KGraph Y.card (Sigma V))
    {Ω B : Finset (LocalVertices V Y)} (hB : B ⊆ Ω) :
    relativeDensity (hostEdges G Ω) B = relativeDensity G.edges (B.image toEdge) := by
  rw [relativeDensity, hostEdges_inter G hB, card_hostEdges,
    relativeDensity, Finset.card_image_of_injective _ toEdge_injective]

end LocalVertices

variable [Fintype I] [∀ i, Fintype (V i)]

/-- A crossing unordered clique-union test always lies in the corresponding
actual crossing ambient clique set. -/
theorem IsCrossingCliqueUnion.subset
    {L : KGraph r (Sigma V)} {Y : Finset I} {B : Finset (Finset (Sigma V))}
    (hB : IsCrossingCliqueUnion L Y q B) : B ⊆ crossingCliques L Y := by
  obtain ⟨Q, hQ, rfl⟩ := hB
  intro E hE
  obtain ⟨j, hj⟩ := (mem_crossingCliqueUnion Q Y E).mp hE
  obtain ⟨hc, hcross, hsupp⟩ := (mem_crossingCliques (Q j) Y E).mp hj
  exact (mem_crossingCliques L Y E).mpr ⟨hc.mono_graph (hQ j), hcross, hsupp⟩

/-- Relative regularity for the actual crossing clique-union tests is
identical in local coordinates and in the unordered host hypergraph. -/
theorem partite_regularity_iff
    (S : ∀ X : Face r I, Finset (LocalVertices V X.val)) (Y : Finset I)
    (G : KGraph Y.card (Sigma V)) (q : ℕ) (d δ : ℝ) :
    RegularOn (LocalVertices.hostEdges G (LocalVertices.cliqueDomain S Y))
        (LocalVertices.cliqueDomain S Y) (LocalVertices.IsCliqueUnion S Y q) d δ ↔
      RegularOn G.edges (crossingCliques (partiteGraph S) Y)
        (IsCrossingCliqueUnion (partiteGraph S) Y q) d δ := by
  constructor
  · intro h B hB _ hlarge
    obtain ⟨Q, hQ, rfl⟩ := hB
    let T := LocalVertices.cliqueUnion (fun j => localRelations (Q j)) Y
    have hT : LocalVertices.IsCliqueUnion S Y q T :=
      ⟨fun j => localRelations (Q j),
        fun j => localRelations_subset_of_edges_subset (hQ j), rfl⟩
    have himage : T.image LocalVertices.toEdge = crossingCliqueUnion Q Y :=
      image_localRelations_cliqueUnion Q Y
    have hcard : (crossingCliqueUnion Q Y).card = T.card := by
      rw [← himage, Finset.card_image_of_injective _ LocalVertices.toEdge_injective]
    have hsize : δ * ((LocalVertices.cliqueDomain S Y).card : ℝ) ≤ T.card := by
      simpa only [card_crossingCliques, hcard] using hlarge
    have hh := h T hT hT.subset hsize
    rw [LocalVertices.relativeDensity_hostEdges_subset G hT.subset, himage] at hh
    exact hh
  · intro h B hB hBΩ hlarge
    have htest := (isCliqueUnion_iff_image S Y q B).mp hB
    have hsize : δ * ((crossingCliques (partiteGraph S) Y).card : ℝ) ≤
        (B.image LocalVertices.toEdge).card := by
      simpa only [card_crossingCliques,
        Finset.card_image_of_injective _ LocalVertices.toEdge_injective] using hlarge
    have hh := h (B.image LocalVertices.toEdge) htest htest.subset hsize
    rw [LocalVertices.relativeDensity_hostEdges_subset G hBΩ]
    exact hh

/-- The same local/unordered transport also preserves every unnormalized
discrepancy bound, including empty ambient and test sets. -/
theorem partite_discrepancy_iff
    (S : ∀ X : Face r I, Finset (LocalVertices V X.val)) (Y : Finset I)
    (G : KGraph Y.card (Sigma V)) (q : ℕ) (d θ : ℝ) :
    DiscrepancyOn (LocalVertices.hostEdges G (LocalVertices.cliqueDomain S Y))
        (LocalVertices.cliqueDomain S Y) (LocalVertices.IsCliqueUnion S Y q) d θ ↔
      DiscrepancyOn G.edges (crossingCliques (partiteGraph S) Y)
        (IsCrossingCliqueUnion (partiteGraph S) Y q) d θ := by
  have hdisc (B : Finset (LocalVertices V Y))
      (hB : B ⊆ LocalVertices.cliqueDomain S Y) :
      discrepancy (LocalVertices.hostEdges G (LocalVertices.cliqueDomain S Y)) B d =
        discrepancy G.edges (B.image LocalVertices.toEdge) d := by
    rw [discrepancy, LocalVertices.hostEdges_inter G hB, LocalVertices.card_hostEdges,
      discrepancy, Finset.card_image_of_injective _ LocalVertices.toEdge_injective]
  constructor
  · intro h B hB _
    obtain ⟨Q, hQ, rfl⟩ := hB
    let T := LocalVertices.cliqueUnion (fun j => localRelations (Q j)) Y
    have hT : LocalVertices.IsCliqueUnion S Y q T :=
      ⟨fun j => localRelations (Q j),
        fun j => localRelations_subset_of_edges_subset (hQ j), rfl⟩
    have himage : T.image LocalVertices.toEdge = crossingCliqueUnion Q Y :=
      image_localRelations_cliqueUnion Q Y
    have hh := h T hT hT.subset
    rw [hdisc T hT.subset, himage] at hh
    simpa only [card_crossingCliques] using hh
  · intro h B hB hBΩ
    have htest := (isCliqueUnion_iff_image S Y q B).mp hB
    have hh := h (B.image LocalVertices.toEdge) htest htest.subset
    rw [hdisc B hBΩ]
    simpa only [card_crossingCliques] using hh

end SingletonTransfer.Regularity
