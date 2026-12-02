module

public import SingletonTransfer.Regularity.HierarchyFaceEncoding
public import SingletonTransfer.Regularity.TwoScaleDensity
public import SingletonTransfer.Regularity.FamilyFaceRegularityCounts

/-!
# Host regularization retaining an entire prescribed hierarchy

Encode the complete local lower profiles before applying face regularity.
The resulting face labels remember every original face label, with one
complexity bound chosen before all clusters, hierarchies, and host relations.
The coarse/fine version also preserves actual densities outside a quantified
exceptional set. No lower-layer equitability of the refined labels is asserted.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open scoped BigOperators

universe u v w

attribute [local instance] Classical.propDecidable

/-- A uniform face refinement regularizes a finite family while retaining
every label in the prescribed hierarchy. The test schedule is evaluated on
the actual output face sizes. -/
theorem exists_hierarchy_face_regularity_bound (k : ℕ) (I : Type u)
    [Fintype I] [LinearOrder I] (a : ℕ → ℕ) (c : ℕ)
    (r : (Face (k - 1) I → ℕ) → ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t : ℕ, 0 < t ∧
      ∀ (V : I → Type v) [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
        (J : Type w) [Fintype J], Fintype.card J ≤ c →
        ∀ (P : Labeling V (k - 1) a)
          (E : J → ∀ e : Face k I, Finset (LocalVertices V e.val)),
          ∃ Q : FacePartition k I V, Q.CapturesHierarchy P ∧
            (∀ X, Q.size X ≤ t) ∧
            ∀ j e, Q.badMass e (E j e) (r Q.size) δ < δ := by
  let b := ∏ j ∈ Finset.Icc 1 (k - 1), a j ^ (k - 1).choose j
  let M : ℝ := (c : ℝ) * Fintype.card (Face k I)
  let L := energyStepCount M (δ ^ 4)
  refine ⟨max 1 (scheduledFaceRefinementBound k r b L),
    lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro V _ _ J _ hJ P E
  have hM : (Fintype.card J : ℝ) * Fintype.card (Face k I) ≤ M :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hJ) (Nat.cast_nonneg _)
  obtain ⟨Q, hQP, hsize, hgood⟩ :=
    P.asFacePartition.exists_bounded_family_face_regularity E r hδ
      (fun X => asFacePartition_size_le P X) L
      (hM.trans_lt (energyStepCount_spec M (pow_pos hδ 4)))
  exact ⟨Q, hQP.capturesHierarchy,
    fun X => (hsize X).trans (le_max_right _ _), hgood⟩

/-- The same hierarchy-preserving construction for genuine hypergraph
hosts, measured by their actual irregular clique counts. -/
theorem exists_hierarchy_host_face_regularity_bound (k : ℕ) (I : Type u)
    [Fintype I] [LinearOrder I] (a : ℕ → ℕ) (c : ℕ) (hk : 3 ≤ k)
    (r : (Face (k - 1) I → ℕ) → ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t : ℕ, 0 < t ∧
      ∀ (V : I → Type v) [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
        (J : Type w) [Fintype J], Fintype.card J ≤ c →
        ∀ (P : Labeling V (k - 1) a) (G : J → KGraph k (Sigma V)),
          ∃ Q : FacePartition k I V, Q.CapturesHierarchy P ∧
            (∀ X, Q.size X ≤ t) ∧ ∀ j e,
              (∑ p : Q.Profile e,
                if (G j).CliqueRegular (partiteGraph (Q.polyadRelations e p)) (r Q.size)
                    (relativeDensity (G j).edges
                      ((partiteGraph (Q.polyadRelations e p)).cliqueGraph k).edges) δ
                then 0 else
                  (((partiteGraph (Q.polyadRelations e p)).cliqueGraph k).edges.card : ℝ)) <
                δ * (Fintype.card (LocalVertices V e.val) : ℝ) := by
  obtain ⟨t, ht, h⟩ := exists_hierarchy_face_regularity_bound k I a c r hδ
  refine ⟨t, ht, ?_⟩
  intro V _ _ J _ hJ P G
  obtain ⟨Q, hQP, hsize, hgood⟩ :=
    h V J hJ P (fun j e => LocalVertices.hostRelation (G j) e.val)
  refine ⟨Q, hQP, hsize, fun j e => ?_⟩
  have hpred :
      (fun p => RegularOn (LocalVertices.hostRelation (G j) e.val) (Q.cell e p)
        (FacePartition.FaceTest (r Q.size) e)
        (relativeDensity (LocalVertices.hostRelation (G j) e.val) (Q.cell e p)) δ) =
      (fun p => (G j).CliqueRegular (partiteGraph (Q.polyadRelations e p)) (r Q.size)
        (relativeDensity (G j).edges
          ((partiteGraph (Q.polyadRelations e p)).cliqueGraph k).edges) δ) := by
    funext p
    exact propext (Q.faceRegular_at_density_iff_cliqueRegular hk e p (G j) (r Q.size) δ)
  have hc := (Q.badMass_lt_iff_irregularMass_lt e
    (LocalVertices.hostRelation (G j) e.val) (r Q.size) δ).mp (hgood j e)
  rw [hpred, Q.irregularMass_eq_sum_cliqueGraph hk e] at hc
  exact hc

/-- Coarse and fine regularizations remember the same initial full hierarchy.
The summed density-change budget applies to their actual shared polyads. -/
theorem exists_hierarchy_two_scale_density_bound (k : ℕ) (I : Type u)
    [Fintype I] [LinearOrder I] (a : ℕ → ℕ) (c : ℕ)
    (r : (Face (k - 1) I → ℕ) → (Face (k - 1) I → ℕ) → ℕ)
    (δ : (Face (k - 1) I → ℕ) → ℝ) (hδ : ∀ b, 0 < δ b)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ t : ℕ, 0 < t ∧
      ∀ (V : I → Type v) [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
        (J : Type w) [Fintype J], Fintype.card J ≤ c →
        ∀ (P₀ : Labeling V (k - 1) a)
          (E : J → ∀ e : Face k I, Finset (LocalVertices V e.val)),
          ∃ P Q : FacePartition k I V,
            P.CapturesHierarchy P₀ ∧ Q.CapturesHierarchy P₀ ∧ Q.Refines P ∧
            (∀ X, P.size X ≤ t) ∧ (∀ X, Q.size X ≤ t) ∧
            (∀ j e, Q.badMass e (E j e) (r P.size Q.size) (δ P.size) < δ P.size) ∧
            (∑ j, ∑ e : Face k I,
              ((FacePartition.densityChangeSet P Q e (E j e) η).card : ℝ) /
                Fintype.card (LocalVertices V e.val)) ≤ ε := by
  let b := ∏ j ∈ Finset.Icc 1 (k - 1), a j ^ (k - 1).choose j
  obtain ⟨t, _ht, h⟩ := FacePartition.exists_two_scale_density_bound
    k I c b r δ hδ hε hη
  refine ⟨max 1 t, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro V _ _ J _ hJ P₀ E
  obtain ⟨P, Q, hP₀, hQP, hreg, hP, hQ, hchange⟩ :=
    h V J hJ P₀.asFacePartition (fun X => asFacePartition_size_le P₀ X) E
  exact ⟨P, Q, hP₀.capturesHierarchy, (hQP.trans hP₀).capturesHierarchy,
    hQP, fun X => (hP X).trans (le_max_right _ _),
    fun X => (hQ X).trans (le_max_right _ _), hreg, hchange⟩

end SingletonTransfer.Regularity.ComplexPartition
