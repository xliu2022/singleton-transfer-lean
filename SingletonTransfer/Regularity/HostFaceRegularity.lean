module

public import SingletonTransfer.Regularity.FaceRegularityExistence
public import SingletonTransfer.Regularity.PolyadClique

/-!
# Simultaneous top-face regularity for actual hypergraph hosts

The bound is chosen before the cluster vertex sets and the host hypergraph.
One shared face partition works for every cluster constituent. Irregular
polyads are measured by their actual clique counts, and regularity uses the
host's actual relative density in each lower graph.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.FacePartition

universe u v

open scoped BigOperators

attribute [local instance] Classical.propDecidable

section Host

variable {k : ℕ} {I : Type u} [LinearOrder I] [Fintype I]
  {V : I → Type v} [∀ i, Fintype (V i)] (P : FacePartition k I V)

/-- The density on local assignments is exactly the actual host density
in the clique graph of the corresponding polyad. -/
theorem host_cell_relativeDensity (hk : 3 ≤ k) (e : Face k I)
    (p : P.Profile e) (G : KGraph k (Sigma V)) :
    relativeDensity (LocalVertices.hostRelation G e.val) (P.cell e p) =
      relativeDensity G.edges
        ((partiteGraph (P.polyadRelations e p)).cliqueGraph k).edges := by
  rcases e with ⟨Y, hY⟩
  subst k
  rw [LocalVertices.relativeDensity_hostRelation,
    P.image_cell_eq_cliqueGraph hk ⟨Y, rfl⟩ p]

/-- The face-test condition at the cell density is precisely actual
hypergraph regularity at the actual polyad density. -/
theorem faceRegular_at_density_iff_cliqueRegular (hk : 3 ≤ k) (e : Face k I)
    (p : P.Profile e) (G : KGraph k (Sigma V)) (q : ℕ) (δ : ℝ) :
    RegularOn (LocalVertices.hostRelation G e.val) (P.cell e p) (FaceTest q e)
      (relativeDensity (LocalVertices.hostRelation G e.val) (P.cell e p)) δ ↔
      G.CliqueRegular (partiteGraph (P.polyadRelations e p)) q
        (relativeDensity G.edges
          ((partiteGraph (P.polyadRelations e p)).cliqueGraph k).edges) δ := by
  rw [P.host_cell_relativeDensity hk e p G]
  exact P.faceRegular_iff_cliqueRegular hk e p G q _ δ

/-- Counting local assignments in a polyad counts its actual cliques once. -/
theorem card_cell_eq_card_cliqueGraph (hk : 3 ≤ k) (e : Face k I)
    (p : P.Profile e) :
    (P.cell e p).card =
      ((partiteGraph (P.polyadRelations e p)).cliqueGraph k).edges.card := by
  rw [← P.image_cell_eq_cliqueGraph hk e p,
    Finset.card_image_of_injective _ LocalVertices.toEdge_injective]

/-- Irregular mass is the sum of actual clique counts over the bad polyads. -/
theorem irregularMass_eq_sum_cliqueGraph (hk : 3 ≤ k) (e : Face k I)
    (regular : P.Profile e → Prop) :
    P.irregularMass e Finset.univ regular =
      ∑ p : P.Profile e, if regular p then 0 else
        (((partiteGraph (P.polyadRelations e p)).cliqueGraph k).edges.card : ℝ) := by
  unfold irregularMass
  apply Finset.sum_congr rfl
  intro p _
  have hcell : P.cellEdges e Finset.univ p = P.cell e p := rfl
  rw [hcell, P.card_cell_eq_card_cliqueGraph hk e p]

end Host

/-- For fixed parameters, a single bounded face partition makes the actual
bad-clique count small on every constituent of every finite hypergraph host.
The same bound works for all choices of nonempty clusters and host edges. -/
theorem exists_host_face_regularity_bound_counts (k m q : ℕ) (hk : 3 ≤ k)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ t : ℕ, 0 < t ∧
      ∀ (V : Fin m → Type v) [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
        (G : KGraph k (Sigma V)),
        ∃ P : FacePartition k (Fin m) V,
          (∀ X, P.size X ≤ t) ∧ ∀ e,
            P.irregularMass e Finset.univ
              (fun p => G.CliqueRegular (partiteGraph (P.polyadRelations e p)) q
                (relativeDensity G.edges
                  ((partiteGraph (P.polyadRelations e p)).cliqueGraph k).edges) δ) <
              δ * (Fintype.card (LocalVertices V e.val) : ℝ) := by
  obtain ⟨t, ht, h⟩ := exists_face_regularity_bound_counts.{v} k m q hδ
  refine ⟨t, ht, ?_⟩
  intro V _ _ G
  obtain ⟨P, hsize, hgood⟩ := h V (fun e => LocalVertices.hostRelation G e.val)
  refine ⟨P, hsize, ?_⟩
  intro e
  have hpred :
      (fun p => RegularOn (LocalVertices.hostRelation G e.val) (P.cell e p) (FaceTest q e)
        (relativeDensity (LocalVertices.hostRelation G e.val) (P.cell e p)) δ) =
      (fun p => G.CliqueRegular (partiteGraph (P.polyadRelations e p)) q
        (relativeDensity G.edges
          ((partiteGraph (P.polyadRelations e p)).cliqueGraph k).edges) δ) := by
    funext p
    apply propext
    -- Align the concrete index equality with the generic host bridge.
    have hD : instDecidableEqFin m =
        (fun a b => Classical.propDecidable (a = b)) := Subsingleton.elim _ _
    rw [hD]
    exact P.faceRegular_at_density_iff_cliqueRegular hk e p G q δ
  simpa only [hpred] using hgood e

/-- The same simultaneous conclusion written directly as a sum of the
actual clique counts of the irregular lower graphs. -/
theorem exists_host_face_regularity_bound_clique_counts (k m q : ℕ) (hk : 3 ≤ k)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ t : ℕ, 0 < t ∧
      ∀ (V : Fin m → Type v) [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
        (G : KGraph k (Sigma V)),
        ∃ P : FacePartition k (Fin m) V,
          (∀ X, P.size X ≤ t) ∧ ∀ e,
            (∑ p : P.Profile e,
              if G.CliqueRegular (partiteGraph (P.polyadRelations e p)) q
                  (relativeDensity G.edges
                    ((partiteGraph (P.polyadRelations e p)).cliqueGraph k).edges) δ
              then 0 else
                (((partiteGraph (P.polyadRelations e p)).cliqueGraph k).edges.card : ℝ)) <
              δ * (Fintype.card (LocalVertices V e.val) : ℝ) := by
  obtain ⟨t, ht, h⟩ := exists_host_face_regularity_bound_counts.{v} k m q hk hδ
  refine ⟨t, ht, ?_⟩
  intro V _ _ G
  obtain ⟨P, hsize, hgood⟩ := h V G
  refine ⟨P, hsize, ?_⟩
  intro e
  have hD : instDecidableEqFin m =
      (fun a b => Classical.propDecidable (a = b)) := Subsingleton.elim _ _
  rw [hD] at hgood ⊢
  rw [← P.irregularMass_eq_sum_cliqueGraph hk e]
  exact hgood e

/-- A normalized form: the fraction of crossing assignments in actual
irregular polyads is less than the prescribed error on every constituent. -/
theorem exists_host_face_regularity_bound (k m q : ℕ) (hk : 3 ≤ k)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ t : ℕ, 0 < t ∧
      ∀ (V : Fin m → Type v) [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
        (G : KGraph k (Sigma V)),
        ∃ P : FacePartition k (Fin m) V,
          (∀ X, P.size X ≤ t) ∧ ∀ e,
            P.irregularMass e Finset.univ
              (fun p => G.CliqueRegular (partiteGraph (P.polyadRelations e p)) q
                (relativeDensity G.edges
                  ((partiteGraph (P.polyadRelations e p)).cliqueGraph k).edges) δ) /
              (Fintype.card (LocalVertices V e.val) : ℝ) < δ := by
  obtain ⟨t, ht, h⟩ := exists_host_face_regularity_bound_counts.{v} k m q hk hδ
  refine ⟨t, ht, ?_⟩
  intro V _ _ G
  obtain ⟨P, hsize, hgood⟩ := h V G
  refine ⟨P, hsize, ?_⟩
  intro e
  exact (div_lt_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mpr (hgood e)

end SingletonTransfer.Regularity.FacePartition
