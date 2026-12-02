module

public import SingletonTransfer.Regularity.ScheduledFaceRegularity
public import SingletonTransfer.Regularity.HostFaceRegularity

/-!
# Actual host regularity at the schedule of the output partition

A prescribed function of the entire output face-size vector determines the
test count. One common partition satisfies that exact request on every
constituent. The fixed error and the finite envelope of the schedule choose
a uniform size bound before the clusters and actual hypergraph host.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.FacePartition

universe v

open scoped BigOperators

attribute [local instance] Classical.propDecidable

/-- The scheduled existence theorem as an actual irregular-clique count. -/
theorem exists_scheduled_face_regularity_bound_counts (k m : ℕ)
    (r : (Face (k - 1) (Fin m) → ℕ) → ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t : ℕ, 0 < t ∧
      ∀ (V : Fin m → Type v) [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
        (E : ∀ e : Face k (Fin m), Finset (LocalVertices V e.val)),
        ∃ P : FacePartition k (Fin m) V,
          (∀ X, P.size X ≤ t) ∧ ∀ e,
            P.irregularMass e Finset.univ
              (fun p => RegularOn (E e) (P.cell e p) (FaceTest (r P.size) e)
                (relativeDensity (E e) (P.cell e p)) δ) <
              δ * (Fintype.card (LocalVertices V e.val) : ℝ) := by
  obtain ⟨t, ht, h⟩ := exists_scheduled_face_regularity_bound.{v} k m r hδ
  refine ⟨t, ht, ?_⟩
  intro V _ _ E
  obtain ⟨P, hsize, hgood⟩ := h V E
  refine ⟨P, hsize, ?_⟩
  intro e
  let F : Fintype (LocalVertices V e.val) := inferInstance
  let F' : Fintype (LocalVertices V e.val) := by
    clear F
    letI : DecidableEq (Fin m) := fun a b => Classical.propDecidable (a = b)
    exact inferInstance
  have hF : F = F' := Subsingleton.elim _ _
  change P.irregularMass e (@Finset.univ _ F)
    (fun p => RegularOn (E e) (P.cell e p) (FaceTest (r P.size) e)
      (relativeDensity (E e) (P.cell e p)) δ) <
    δ * (@Fintype.card (LocalVertices V e.val) F : ℝ)
  rw [hF]
  exact (P.badMass_lt_iff_irregularMass_lt e (E e) (r P.size) δ).mp (hgood e)

/-- For every finite host, one bounded shared partition is genuinely
clique-regular with the test count requested by its actual size vector. -/
theorem exists_scheduled_host_face_regularity_bound_counts (k m : ℕ) (hk : 3 ≤ k)
    (r : (Face (k - 1) (Fin m) → ℕ) → ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t : ℕ, 0 < t ∧
      ∀ (V : Fin m → Type v) [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
        (G : KGraph k (Sigma V)),
        ∃ P : FacePartition k (Fin m) V,
          (∀ X, P.size X ≤ t) ∧ ∀ e,
            P.irregularMass e Finset.univ
              (fun p => G.CliqueRegular (partiteGraph (P.polyadRelations e p)) (r P.size)
                (relativeDensity G.edges
                  ((partiteGraph (P.polyadRelations e p)).cliqueGraph k).edges) δ) <
              δ * (Fintype.card (LocalVertices V e.val) : ℝ) := by
  obtain ⟨t, ht, h⟩ := exists_scheduled_face_regularity_bound_counts.{v} k m r hδ
  refine ⟨t, ht, ?_⟩
  intro V _ _ G
  obtain ⟨P, hsize, hgood⟩ := h V (fun e => LocalVertices.hostRelation G e.val)
  refine ⟨P, hsize, ?_⟩
  intro e
  have hpred :
      (fun p => RegularOn (LocalVertices.hostRelation G e.val) (P.cell e p)
        (FaceTest (r P.size) e)
        (relativeDensity (LocalVertices.hostRelation G e.val) (P.cell e p)) δ) =
      (fun p => G.CliqueRegular (partiteGraph (P.polyadRelations e p)) (r P.size)
        (relativeDensity G.edges
          ((partiteGraph (P.polyadRelations e p)).cliqueGraph k).edges) δ) := by
    funext p
    apply propext
    have hD : instDecidableEqFin m =
        (fun a b => Classical.propDecidable (a = b)) := Subsingleton.elim _ _
    rw [hD]
    exact P.faceRegular_at_density_iff_cliqueRegular hk e p G (r P.size) δ
  simpa only [hpred] using hgood e

/-- The exact scheduled host conclusion, expressed as actual bad clique counts. -/
theorem exists_scheduled_host_face_regularity_bound_clique_counts (k m : ℕ) (hk : 3 ≤ k)
    (r : (Face (k - 1) (Fin m) → ℕ) → ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t : ℕ, 0 < t ∧
      ∀ (V : Fin m → Type v) [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
        (G : KGraph k (Sigma V)),
        ∃ P : FacePartition k (Fin m) V,
          (∀ X, P.size X ≤ t) ∧ ∀ e,
            (∑ p : P.Profile e,
              if G.CliqueRegular (partiteGraph (P.polyadRelations e p)) (r P.size)
                  (relativeDensity G.edges
                    ((partiteGraph (P.polyadRelations e p)).cliqueGraph k).edges) δ
              then 0 else
                (((partiteGraph (P.polyadRelations e p)).cliqueGraph k).edges.card : ℝ)) <
              δ * (Fintype.card (LocalVertices V e.val) : ℝ) := by
  obtain ⟨t, ht, h⟩ := exists_scheduled_host_face_regularity_bound_counts.{v} k m hk r hδ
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

/-- The fraction of actual crossing assignments in irregular polyads is
small for the test schedule evaluated on the actual output partition. -/
theorem exists_scheduled_host_face_regularity_bound (k m : ℕ) (hk : 3 ≤ k)
    (r : (Face (k - 1) (Fin m) → ℕ) → ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t : ℕ, 0 < t ∧
      ∀ (V : Fin m → Type v) [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
        (G : KGraph k (Sigma V)),
        ∃ P : FacePartition k (Fin m) V,
          (∀ X, P.size X ≤ t) ∧ ∀ e,
            P.irregularMass e Finset.univ
              (fun p => G.CliqueRegular (partiteGraph (P.polyadRelations e p)) (r P.size)
                (relativeDensity G.edges
                  ((partiteGraph (P.polyadRelations e p)).cliqueGraph k).edges) δ) /
              (Fintype.card (LocalVertices V e.val) : ℝ) < δ := by
  obtain ⟨t, ht, h⟩ := exists_scheduled_host_face_regularity_bound_counts.{v} k m hk r hδ
  refine ⟨t, ht, ?_⟩
  intro V _ _ G
  obtain ⟨P, hsize, hgood⟩ := h V G
  refine ⟨P, hsize, ?_⟩
  intro e
  exact (div_lt_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mpr (hgood e)

end SingletonTransfer.Regularity.FacePartition
