module

public import SingletonTransfer.Regularity.FamilyFaceRegularity
public import SingletonTransfer.Regularity.HostFaceRegularity

/-!
# Actual irregular-clique counts for a family of hosts

The same refinement works for every host in a finite family. The normalized
bad mass is converted to actual clique counts in each constituent, using the
existing identification of face tests with genuine hypergraph clique tests.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.FacePartition

open scoped BigOperators

universe u v w

attribute [local instance] Classical.propDecidable

variable {k : ℕ} {I : Type u} [Fintype I] [LinearOrder I]
  {V : I → Type v} [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
  {J : Type w} [Fintype J]

/-- A common family refinement with an actual bad-assignment count on
each constituent and for each member of the finite family. -/
theorem exists_bounded_family_face_regularity_counts (P : FacePartition k I V)
    (E : J → ∀ e : Face k I, Finset (LocalVertices V e.val))
    (r : (Face (k - 1) I → ℕ) → ℕ) {δ : ℝ} (hδ : 0 < δ) {t : ℕ}
    (ht : ∀ X, P.size X ≤ t) (L : ℕ)
    (hL : (Fintype.card J : ℝ) * Fintype.card (Face k I) < δ ^ 4 * (L : ℝ)) :
    ∃ Q : FacePartition k I V, Q.Refines P ∧
      (∀ X, Q.size X ≤ scheduledFaceRefinementBound k r t L) ∧
      ∀ j e, Q.irregularMass e Finset.univ
        (fun p => RegularOn (E j e) (Q.cell e p) (FaceTest (r Q.size) e)
          (relativeDensity (E j e) (Q.cell e p)) δ) <
        δ * (Fintype.card (LocalVertices V e.val) : ℝ) := by
  obtain ⟨Q, hQP, hsize, hgood⟩ :=
    P.exists_bounded_family_face_regularity E r hδ ht L hL
  refine ⟨Q, hQP, hsize, fun j e => ?_⟩
  exact (Q.badMass_lt_iff_irregularMass_lt e (E j e) (r Q.size) δ).mp (hgood j e)

/-- The actual hypergraph version keeps the initial face partition and
uses the density of each host in each actual polyad. -/
theorem exists_bounded_family_host_regularity_counts (P : FacePartition k I V)
    (hk : 3 ≤ k) (G : J → KGraph k (Sigma V))
    (r : (Face (k - 1) I → ℕ) → ℕ) {δ : ℝ} (hδ : 0 < δ) {t : ℕ}
    (ht : ∀ X, P.size X ≤ t) (L : ℕ)
    (hL : (Fintype.card J : ℝ) * Fintype.card (Face k I) < δ ^ 4 * (L : ℝ)) :
    ∃ Q : FacePartition k I V, Q.Refines P ∧
      (∀ X, Q.size X ≤ scheduledFaceRefinementBound k r t L) ∧
      ∀ j e, Q.irregularMass e Finset.univ
        (fun p => (G j).CliqueRegular (partiteGraph (Q.polyadRelations e p)) (r Q.size)
          (relativeDensity (G j).edges
            ((partiteGraph (Q.polyadRelations e p)).cliqueGraph k).edges) δ) <
        δ * (Fintype.card (LocalVertices V e.val) : ℝ) := by
  obtain ⟨Q, hQP, hsize, hgood⟩ :=
    P.exists_bounded_family_face_regularity_counts
      (fun j e => LocalVertices.hostRelation (G j) e.val) r hδ ht L hL
  refine ⟨Q, hQP, hsize, fun j e => ?_⟩
  have hpred :
      (fun p => RegularOn (LocalVertices.hostRelation (G j) e.val) (Q.cell e p)
        (FaceTest (r Q.size) e)
        (relativeDensity (LocalVertices.hostRelation (G j) e.val) (Q.cell e p)) δ) =
      (fun p => (G j).CliqueRegular (partiteGraph (Q.polyadRelations e p)) (r Q.size)
        (relativeDensity (G j).edges
          ((partiteGraph (Q.polyadRelations e p)).cliqueGraph k).edges) δ) := by
    funext p
    exact propext (Q.faceRegular_at_density_iff_cliqueRegular hk e p (G j) (r Q.size) δ)
  simpa only [hpred] using hgood j e

/-- Expressing the family conclusion as a sum of actual bad clique counts
does not require equal profile volumes. -/
theorem exists_bounded_family_host_regularity_clique_counts (P : FacePartition k I V)
    (hk : 3 ≤ k) (G : J → KGraph k (Sigma V))
    (r : (Face (k - 1) I → ℕ) → ℕ) {δ : ℝ} (hδ : 0 < δ) {t : ℕ}
    (ht : ∀ X, P.size X ≤ t) (L : ℕ)
    (hL : (Fintype.card J : ℝ) * Fintype.card (Face k I) < δ ^ 4 * (L : ℝ)) :
    ∃ Q : FacePartition k I V, Q.Refines P ∧
      (∀ X, Q.size X ≤ scheduledFaceRefinementBound k r t L) ∧
      ∀ j e, (∑ p : Q.Profile e,
        if (G j).CliqueRegular (partiteGraph (Q.polyadRelations e p)) (r Q.size)
            (relativeDensity (G j).edges
              ((partiteGraph (Q.polyadRelations e p)).cliqueGraph k).edges) δ
        then 0 else
          (((partiteGraph (Q.polyadRelations e p)).cliqueGraph k).edges.card : ℝ)) <
        δ * (Fintype.card (LocalVertices V e.val) : ℝ) := by
  obtain ⟨Q, hQP, hsize, hgood⟩ :=
    P.exists_bounded_family_host_regularity_counts hk G r hδ ht L hL
  refine ⟨Q, hQP, hsize, fun j e => ?_⟩
  rw [← Q.irregularMass_eq_sum_cliqueGraph hk e]
  exact hgood j e

end SingletonTransfer.Regularity.FacePartition
