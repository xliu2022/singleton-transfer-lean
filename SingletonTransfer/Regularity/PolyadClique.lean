module

public import SingletonTransfer.Regularity.PartiteSupport
public import SingletonTransfer.Regularity.FaceRegularityStep
public import SingletonTransfer.Regularity.FaceRefinementCliqueTests

/-!
# Actual lower hypergraphs for individual polyads

The prescribed labels on a profile define actual lower-face relations,
empty outside its cluster set. Their crossing clique domain is exactly the
polyad cell. Unrestricted face-union witnesses can be trimmed to these cells,
so the relative regularity used in face refinement agrees with genuine
hypergraph clique-union regularity.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

universe u v

attribute [local instance] Classical.propDecidable

namespace LocalVertices

variable {I : Type u} {V : I → Type v} [∀ i, Fintype (V i)]

/-- The actual host relation on all crossing assignments to the selected clusters. -/
def hostRelation {k : ℕ} (G : KGraph k (Sigma V)) (Y : Finset I) :
    Finset (LocalVertices V Y) :=
  Finset.univ.filter fun a => toEdge a ∈ G.edges

@[simp] theorem mem_hostRelation {k : ℕ} (G : KGraph k (Sigma V)) (Y : Finset I)
    (a : LocalVertices V Y) : a ∈ hostRelation G Y ↔ toEdge a ∈ G.edges := by
  simp only [hostRelation, Finset.mem_filter, Finset.mem_univ, true_and]

theorem relativeDensity_hostRelation {Y : Finset I} (G : KGraph Y.card (Sigma V))
    (B : Finset (LocalVertices V Y)) :
    relativeDensity (hostRelation G Y) B = relativeDensity G.edges (B.image toEdge) := by
  have he : hostRelation G Y ∩ B = hostEdges G B := by
    ext a
    simp only [Finset.mem_inter, mem_hostRelation, mem_hostEdges, and_comm]
  rw [relativeDensity, he, card_hostEdges, relativeDensity,
    Finset.card_image_of_injective _ toEdge_injective]

theorem cliqueDomain_inter {r : ℕ}
    (A B : ∀ X : Face r I, Finset (LocalVertices V X.val)) (Y : Finset I) :
    cliqueDomain (fun X => A X ∩ B X) Y = cliqueDomain A Y ∩ cliqueDomain B Y := by
  ext a
  simp only [mem_cliqueDomain, Finset.mem_inter]
  exact ⟨fun h => ⟨fun X hX => (h X hX).1, fun X hX => (h X hX).2⟩,
    fun h X hX => ⟨h.1 X hX, h.2 X hX⟩⟩

theorem cliqueUnion_inter {r q : ℕ}
    (Q : Fin q → ∀ X : Face r I, Finset (LocalVertices V X.val))
    (A : ∀ X : Face r I, Finset (LocalVertices V X.val)) (Y : Finset I) :
    cliqueUnion (fun j X => Q j X ∩ A X) Y = cliqueUnion Q Y ∩ cliqueDomain A Y := by
  ext a
  simp only [mem_cliqueUnion, cliqueDomain_inter, Finset.mem_inter]
  exact exists_and_right

end LocalVertices

namespace FacePartition

variable {k q : ℕ} {I : Type u} [LinearOrder I] {V : I → Type v}
  [∀ i, Fintype (V i)] (P : FacePartition k I V)

/-- The actual lower relation prescribed by a profile. Faces outside the
profile's cluster set have empty relation. -/
def polyadRelations (e : Face k I) (p : P.Profile e) (X : Face (k - 1) I) :
    Finset (LocalVertices V X.val) :=
  Finset.univ.filter fun a => ∃ i : Fin k,
    ∃ h : KGraph.faceTuple e.val e.property i = X, h ▸ p i = P.label X a

@[simp] theorem mem_polyadRelations_face (e : Face k I) (p : P.Profile e)
    (j : Fin k) (a : LocalVertices V (KGraph.faceTuple e.val e.property j).val) :
    a ∈ P.polyadRelations e p (KGraph.faceTuple e.val e.property j) ↔
      P.label (KGraph.faceTuple e.val e.property j) a = p j := by
  simp only [polyadRelations, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, h, he⟩
    have hij := KGraph.faceTuple_injective e.val e.property h
    subst i
    exact he.symm
  · exact fun h => ⟨j, rfl, h.symm⟩

theorem polyadRelations_support (e : Face k I) (p : P.Profile e)
    (X : Face (k - 1) I) (hX : (P.polyadRelations e p X).Nonempty) : X.val ⊆ e.val := by
  obtain ⟨a, ha⟩ := hX
  obtain ⟨i, h, _⟩ := (Finset.mem_filter.mp ha).2
  subst X
  exact KGraph.faceTuple_subset e.val e.property i

/-- The actual lower-face relations have exactly the original profile fiber
as their clique domain. -/
theorem cliqueDomain_polyadRelations (hk : 0 < k) (e : Face k I) (p : P.Profile e) :
    LocalVertices.cliqueDomain (P.polyadRelations e p) e.val = P.cell e p := by
  ext a
  rw [LocalVertices.mem_cliqueDomain, P.mem_cell_iff]
  constructor
  · intro h i
    exact (P.mem_polyadRelations_face e p i _).mp
      (h (KGraph.faceTuple e.val e.property i) (KGraph.faceTuple_subset e.val e.property i))
  · intro h X hX
    obtain ⟨i, rfl⟩ := KGraph.faceTuple_surjective e.val e.property hk X hX
    exact (P.mem_polyadRelations_face e p i _).mpr (h i)

omit P in
theorem faceTest_of_isCliqueUnion (hk : 0 < k)
    {A : ∀ X : Face (k - 1) I, Finset (LocalVertices V X.val)}
    {e : Face k I} {B : Finset (LocalVertices V e.val)}
    (hB : LocalVertices.IsCliqueUnion A e.val q B) : FaceTest q e B := by
  obtain ⟨Q, _, he⟩ := hB
  refine ⟨fun X j => Q j X, ?_⟩
  rw [witnessUnion_eq_cliqueUnion hk]
  exact he

/-- A face-union test contained in one polyad can be intersected with that
polyad's lower cells without changing the test. -/
theorem faceTest_iff_polyadCliqueUnion (hk : 0 < k) (e : Face k I)
    (p : P.Profile e) (B : Finset (LocalVertices V e.val)) (hB : B ⊆ P.cell e p) :
    FaceTest q e B ↔ LocalVertices.IsCliqueUnion (P.polyadRelations e p) e.val q B := by
  constructor
  · rintro ⟨S, he⟩
    refine ⟨fun j X => S X j ∩ P.polyadRelations e p X,
      fun _ _ => Finset.inter_subset_right, ?_⟩
    rw [LocalVertices.cliqueUnion_inter,
      ← witnessUnion_eq_cliqueUnion hk S e, he, P.cliqueDomain_polyadRelations hk]
    exact Finset.inter_eq_left.mpr hB
  · exact faceTest_of_isCliqueUnion hk

/-- The two concrete relative-regularity tests coincide on an individual
actual polyad, even for an empty cell. -/
theorem regularOn_faceTest_iff_polyadCliqueUnion (hk : 0 < k) (e : Face k I)
    (p : P.Profile e) (E : Finset (LocalVertices V e.val)) (d δ : ℝ) :
    RegularOn E (P.cell e p) (FaceTest q e) d δ ↔
      RegularOn E (P.cell e p)
        (LocalVertices.IsCliqueUnion (P.polyadRelations e p) e.val q) d δ := by
  constructor
  · intro h B htest hB hlarge
    exact h B ((P.faceTest_iff_polyadCliqueUnion hk e p B hB).mpr htest) hB hlarge
  · intro h B htest hB hlarge
    exact h B ((P.faceTest_iff_polyadCliqueUnion hk e p B hB).mp htest) hB hlarge

variable [Fintype I]

/-- Each top-layer polyad is the full actual clique graph of its prescribed
lower graph, with every cluster vertex retained in the ambient graph. -/
theorem image_cell_eq_cliqueGraph (hk : 3 ≤ k) (e : Face k I) (p : P.Profile e) :
    (P.cell e p).image LocalVertices.toEdge =
      ((partiteGraph (P.polyadRelations e p)).cliqueGraph k).edges := by
  rw [← P.cliqueDomain_polyadRelations (by omega), image_cliqueDomain]
  rw [crossingCliques_eq_cliqueGraph e.val
    (fun _ hE => crossing_of_mem_partiteGraph _ hE) ?_ (by omega) (by rw [e.property]; omega)]
  · rw [e.property]
  · intro E hE
    obtain ⟨X, a, ha, rfl⟩ := (mem_partiteGraph _ E).mp hE
    rw [LocalVertices.support_toEdge]
    exact P.polyadRelations_support e p X ⟨a, ha⟩

/-- The actual face-test regularity produced by refinement is exactly
hypergraph clique-union regularity of the corresponding lower graph.
This is an equivalence with unchanged `q`, density and error parameters. -/
theorem faceRegular_iff_cliqueRegular (hk : 3 ≤ k) (e : Face k I)
    (p : P.Profile e) (G : KGraph k (Sigma V)) (q : ℕ) (d δ : ℝ) :
    RegularOn (LocalVertices.hostRelation G e.val) (P.cell e p) (FaceTest q e) d δ ↔
      G.CliqueRegular (partiteGraph (P.polyadRelations e p)) q d δ := by
  rcases e with ⟨Y, hY⟩
  subst k
  let e : Face Y.card I := ⟨Y, rfl⟩
  have hkpos : 0 < Y.card := by omega
  have hlocal :
      RegularOn (LocalVertices.hostRelation G Y) (P.cell e p) (FaceTest q e) d δ ↔
        RegularOn (LocalVertices.hostEdges G (LocalVertices.cliqueDomain (P.polyadRelations e p) Y))
          (LocalVertices.cliqueDomain (P.polyadRelations e p) Y)
          (LocalVertices.IsCliqueUnion (P.polyadRelations e p) Y q) d δ := by
    refine (P.regularOn_faceTest_iff_polyadCliqueUnion (q := q) hkpos e p
      (LocalVertices.hostRelation G Y) d δ).trans ?_
    rw [P.cliqueDomain_polyadRelations hkpos e p]
    constructor
    · intro h B hB hBΩ hlarge
      have hh := h B hB hBΩ hlarge
      rw [LocalVertices.relativeDensity_hostRelation] at hh
      rw [LocalVertices.relativeDensity_hostEdges_subset G hBΩ]
      exact hh
    · intro h B hB hBΩ hlarge
      have hh := h B hB hBΩ hlarge
      rw [LocalVertices.relativeDensity_hostEdges_subset G hBΩ] at hh
      rw [LocalVertices.relativeDensity_hostRelation]
      exact hh
  exact hlocal.trans (partite_regularity_iff_cliqueRegular (P.polyadRelations e p) Y
    (P.polyadRelations_support e p) (by omega) (by omega) G q d δ)

end FacePartition
end SingletonTransfer.Regularity
