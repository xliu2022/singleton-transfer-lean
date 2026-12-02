module

public import SingletonTransfer.Regularity.PartiteRegularity

/-!
# Removing the crossing restriction at the top regularity layer

For lower uniformity at least two, a clique of adequate order in a crossing
lower graph is automatically crossing. If all lower edges are supported on
the prescribed clusters, a clique of that cluster count meets every cluster.
This identifies local regularity with the existing actual `CliqueRegular`.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

universe u v

attribute [local instance] Classical.propDecidable

variable {I : Type u} {V : I → Type v} {r : ℕ}

/-- Pair extension inside a clique forces distinct cluster indices. The
lower-uniformity assumption is essential at `r=1`. -/
theorem crossing_of_clique {L : KGraph r (Sigma V)}
    (hL : ∀ E ∈ L.edges, Crossing E) {E : Finset (Sigma V)}
    (hE : L.IsClique E) (hr : 2 ≤ r) (hrE : r ≤ E.card) : Crossing E := by
  intro x hx y hy hxy
  by_cases heq : x = y
  · exact heq
  have hp : ({x, y} : Finset (Sigma V)) ⊆ E := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> assumption
  have hpCard : ({x, y} : Finset (Sigma V)).card ≤ r := by
    rw [Finset.card_pair heq]
    exact hr
  obtain ⟨F, hpF, hFE, hcard⟩ := Finset.exists_subsuperset_card_eq hp hpCard hrE
  exact hL F (hE F hFE hcard) (hpF (by simp)) (hpF (by simp)) hxy

/-- Every vertex of a sufficiently large clique lies in a lower edge, so
the support restriction on lower edges also holds for the whole clique. -/
theorem support_subset_of_clique {L : KGraph r (Sigma V)} {Y : Finset I}
    (hL : ∀ F ∈ L.edges, clusterSupport F ⊆ Y) {E : Finset (Sigma V)}
    (hE : L.IsClique E) (hr : 1 ≤ r) (hrE : r ≤ E.card) : clusterSupport E ⊆ Y := by
  intro i hi
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hi
  have hp : ({v} : Finset (Sigma V)) ⊆ E := Finset.singleton_subset_iff.mpr hv
  have hpCard : ({v} : Finset (Sigma V)).card ≤ r := by simpa only [Finset.card_singleton]
  obtain ⟨F, hpF, hFE, hcard⟩ := Finset.exists_subsuperset_card_eq hp hpCard hrE
  exact hL F (hE F hFE hcard) (Finset.mem_image.mpr ⟨v, hpF (by simp), rfl⟩)

variable [Fintype I] [∀ i, Fintype (V i)]

/-- All cliques of the prescribed cluster count are crossing and meet
exactly those clusters, provided `2≤r≤card Y`. -/
theorem crossingCliques_eq_cliqueGraph
    {L : KGraph r (Sigma V)} (Y : Finset I)
    (hcross : ∀ E ∈ L.edges, Crossing E)
    (hsupport : ∀ E ∈ L.edges, clusterSupport E ⊆ Y)
    (hr : 2 ≤ r) (hrY : r ≤ Y.card) :
    crossingCliques L Y = (L.cliqueGraph Y.card).edges := by
  ext E
  constructor
  · exact fun h => (Finset.mem_filter.mp h).1
  · intro h
    obtain ⟨hcard, hclique⟩ := KGraph.mem_cliqueGraph.mp h
    have hrE : r ≤ E.card := hcard.symm ▸ hrY
    have hc := crossing_of_clique hcross hclique hr hrE
    have hs := support_subset_of_clique hsupport hclique (by omega) hrE
    have heq : clusterSupport E = Y :=
      Finset.eq_of_subset_of_card_le hs (by rw [hc.card_support, hcard])
    exact (mem_crossingCliques L Y E).mpr ⟨hclique, hc, heq⟩

theorem crossingCliqueUnion_eq_cliqueUnion {q : ℕ}
    {L : KGraph r (Sigma V)} (Y : Finset I)
    (hcross : ∀ E ∈ L.edges, Crossing E)
    (hsupport : ∀ E ∈ L.edges, clusterSupport E ⊆ Y)
    (hr : 2 ≤ r) (hrY : r ≤ Y.card)
    (Q : Fin q → KGraph r (Sigma V)) (hQ : ∀ j, (Q j).edges ⊆ L.edges) :
    crossingCliqueUnion Q Y = KGraph.cliqueUnion Q Y.card := by
  ext E
  simp only [mem_crossingCliqueUnion, KGraph.mem_cliqueUnion]
  apply exists_congr
  intro j
  rw [crossingCliques_eq_cliqueGraph Y (fun E hE => hcross E (hQ j hE))
    (fun E hE => hsupport E (hQ j hE)) hr hrY]

/-- For a supported crossing lower graph of uniformity at least two, the
concrete crossing clique-union test family is the full actual test family. -/
theorem isCrossingCliqueUnion_iff {q : ℕ}
    {L : KGraph r (Sigma V)} (Y : Finset I)
    (hcross : ∀ E ∈ L.edges, Crossing E)
    (hsupport : ∀ E ∈ L.edges, clusterSupport E ⊆ Y)
    (hr : 2 ≤ r) (hrY : r ≤ Y.card) (B : Finset (Finset (Sigma V))) :
    IsCrossingCliqueUnion L Y q B ↔ L.IsCliqueUnion Y.card q B := by
  constructor
  · rintro ⟨Q, hQ, he⟩
    exact ⟨Q, hQ, (crossingCliqueUnion_eq_cliqueUnion Y hcross hsupport hr hrY Q hQ).symm.trans he⟩
  · rintro ⟨Q, hQ, he⟩
    exact ⟨Q, hQ, (crossingCliqueUnion_eq_cliqueUnion Y hcross hsupport hr hrY Q hQ).trans he⟩

/-- Keep only lower-face cells whose indices belong to the prescribed
cluster set. Vertices outside these clusters remain as isolated vertices. -/
def restrictRelations
    (S : ∀ X : Face r I, Finset (LocalVertices V X.val)) (Y : Finset I)
    (X : Face r I) : Finset (LocalVertices V X.val) :=
  (S X).filter fun _ => X.val ⊆ Y

omit [Fintype I] [∀ i, Fintype (V i)] in
@[simp] theorem mem_restrictRelations
    (S : ∀ X : Face r I, Finset (LocalVertices V X.val)) (Y : Finset I)
    (X : Face r I) (a : LocalVertices V X.val) :
    a ∈ restrictRelations S Y X ↔ a ∈ S X ∧ X.val ⊆ Y := Finset.mem_filter

omit [Fintype I] in
theorem cliqueDomain_restrictRelations
    (S : ∀ X : Face r I, Finset (LocalVertices V X.val)) (Y : Finset I) :
    LocalVertices.cliqueDomain (restrictRelations S Y) Y = LocalVertices.cliqueDomain S Y := by
  ext a
  simp only [LocalVertices.mem_cliqueDomain, mem_restrictRelations]
  exact ⟨fun h X hX => (h X hX).1, fun h X hX => ⟨h X hX, hX⟩⟩

theorem support_mem_partiteGraph_restrictRelations
    (S : ∀ X : Face r I, Finset (LocalVertices V X.val)) (Y : Finset I)
    {E : Finset (Sigma V)} (hE : E ∈ (partiteGraph (restrictRelations S Y)).edges) :
    clusterSupport E ⊆ Y := by
  obtain ⟨X, a, ha, rfl⟩ := (mem_partiteGraph _ E).mp hE
  rw [LocalVertices.support_toEdge]
  exact ((mem_restrictRelations S Y X a).mp ha).2

/-- On supported face relations of uniformity at least two, local relative
regularity agrees with the existing genuine hypergraph `CliqueRegular`.
The density and error parameters are unchanged. -/
theorem partite_regularity_iff_cliqueRegular
    (S : ∀ X : Face r I, Finset (LocalVertices V X.val)) (Y : Finset I)
    (hS : ∀ X, (S X).Nonempty → X.val ⊆ Y)
    (hr : 2 ≤ r) (hrY : r ≤ Y.card)
    (G : KGraph Y.card (Sigma V)) (q : ℕ) (d δ : ℝ) :
    RegularOn (LocalVertices.hostEdges G (LocalVertices.cliqueDomain S Y))
        (LocalVertices.cliqueDomain S Y) (LocalVertices.IsCliqueUnion S Y q) d δ ↔
      G.CliqueRegular (partiteGraph S) q d δ := by
  have hcross : ∀ E ∈ (partiteGraph S).edges, Crossing E :=
    fun _ hE => crossing_of_mem_partiteGraph S hE
  have hsupp : ∀ E ∈ (partiteGraph S).edges, clusterSupport E ⊆ Y := by
    intro E hE
    obtain ⟨X, a, ha, rfl⟩ := (mem_partiteGraph S E).mp hE
    rw [LocalVertices.support_toEdge]
    exact hS X ⟨a, ha⟩
  have htest : IsCrossingCliqueUnion (partiteGraph S) Y q =
      (partiteGraph S).IsCliqueUnion Y.card q := by
    funext B
    exact propext (isCrossingCliqueUnion_iff Y hcross hsupp hr hrY B)
  rw [partite_regularity_iff, htest,
    crossingCliques_eq_cliqueGraph Y hcross hsupp hr hrY]
  rfl

omit [Fintype I] in
theorem LocalVertices.cliqueUnion_restrictRelations {q : ℕ}
    (Q : Fin q → ∀ X : Face r I, Finset (LocalVertices V X.val)) (Y : Finset I) :
    LocalVertices.cliqueUnion (fun j => restrictRelations (Q j) Y) Y =
      LocalVertices.cliqueUnion Q Y := by
  simp only [LocalVertices.cliqueUnion, cliqueDomain_restrictRelations]

omit [Fintype I] in
/-- Removing lower relations outside the prescribed clusters does not alter
the local test family on those clusters. -/
theorem LocalVertices.isCliqueUnion_restrictRelations_iff {q : ℕ}
    (S : ∀ X : Face r I, Finset (LocalVertices V X.val)) (Y : Finset I)
    (B : Finset (LocalVertices V Y)) :
    LocalVertices.IsCliqueUnion (restrictRelations S Y) Y q B ↔
      LocalVertices.IsCliqueUnion S Y q B := by
  constructor
  · rintro ⟨Q, hQ, he⟩
    refine ⟨Q, ?_, he⟩
    intro j X a ha
    exact ((mem_restrictRelations S Y X a).mp (hQ j X ha)).1
  · rintro ⟨Q, hQ, rfl⟩
    refine ⟨fun j => restrictRelations (Q j) Y, ?_,
      LocalVertices.cliqueUnion_restrictRelations Q Y⟩
    intro j X a ha
    obtain ⟨haQ, hX⟩ := (mem_restrictRelations (Q j) Y X a).mp ha
    exact (mem_restrictRelations S Y X a).mpr ⟨hQ j X haQ, hX⟩

/-- The general local test family is exactly actual hypergraph regularity
inside the lower graph restricted to the selected clusters. This applies
at the top layer `r=k-1` for every `k≥3`. -/
theorem partite_regularity_iff_restricted_cliqueRegular
    (S : ∀ X : Face r I, Finset (LocalVertices V X.val)) (Y : Finset I)
    (hr : 2 ≤ r) (hrY : r ≤ Y.card)
    (G : KGraph Y.card (Sigma V)) (q : ℕ) (d δ : ℝ) :
    RegularOn (LocalVertices.hostEdges G (LocalVertices.cliqueDomain S Y))
        (LocalVertices.cliqueDomain S Y) (LocalVertices.IsCliqueUnion S Y q) d δ ↔
      G.CliqueRegular (partiteGraph (restrictRelations S Y)) q d δ := by
  have hS : ∀ X : Face r I, (restrictRelations S Y X).Nonempty → X.val ⊆ Y := by
    intro X hX
    obtain ⟨a, ha⟩ := hX
    exact ((mem_restrictRelations S Y X a).mp ha).2
  have htest : LocalVertices.IsCliqueUnion (restrictRelations S Y) Y q =
      LocalVertices.IsCliqueUnion S Y q := by
    funext B
    exact propext (LocalVertices.isCliqueUnion_restrictRelations_iff S Y B)
  simpa only [cliqueDomain_restrictRelations, htest] using
    partite_regularity_iff_cliqueRegular (restrictRelations S Y) Y hS hr hrY G q d δ

/-- At lower uniformity at least two, the local domain maps onto the full
actual clique graph of the supported lower relations. -/
theorem image_cliqueDomain_restricted
    (S : ∀ X : Face r I, Finset (LocalVertices V X.val)) (Y : Finset I)
    (hr : 2 ≤ r) (hrY : r ≤ Y.card) :
    (LocalVertices.cliqueDomain S Y).image LocalVertices.toEdge =
      ((partiteGraph (restrictRelations S Y)).cliqueGraph Y.card).edges := by
  rw [← cliqueDomain_restrictRelations S Y, image_cliqueDomain]
  exact crossingCliques_eq_cliqueGraph Y
    (fun _ hE => crossing_of_mem_partiteGraph _ hE)
    (fun _ hE => support_mem_partiteGraph_restrictRelations S Y hE) hr hrY

end SingletonTransfer.Regularity
