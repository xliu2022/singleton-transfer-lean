module

public import SingletonTransfer.Regularity.TwoScaleFaceRegularity
public import SingletonTransfer.Regularity.FamilyEnergyTransfer

/-!
# Two-scale regularization preserving actual polyad densities

Energy stabilization and the exact conditional-average identity produce a
common regular fine partition. The total normalized number of assignments
where any specified colour/constituent changes density by at least `η` is
at most the prescribed budget `ε`. Both partitions retain the initial data.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.FacePartition

open scoped BigOperators

universe u v w

attribute [local instance] Classical.propDecidable

section FixedHost

variable {k : ℕ} {I : Type u} [Fintype I] [LinearOrder I]
  {V : I → Type v} [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
  {J : Type w} [Fintype J]

/-- A fully instantiated finite coarse/fine theorem: regularize at the
coarse error schedule and preserve densities outside an actual count budget. -/
theorem exists_bounded_two_scale_density (P₀ : FacePartition k I V)
    (E : J → ∀ e : Face k I, Finset (LocalVertices V e.val))
    (r : (Face (k - 1) I → ℕ) → (Face (k - 1) I → ℕ) → ℕ)
    (δ : (Face (k - 1) I → ℕ) → ℝ) (hδ : ∀ a, 0 < δ a)
    {M : ℝ} (hM : (Fintype.card J : ℝ) * Fintype.card (Face k I) ≤ M)
    {t : ℕ} (ht : ∀ X, P₀.size X ≤ t) {ε η : ℝ} (hη : 0 < η)
    (L : ℕ) (hL : M < (ε * η ^ 2) * (L : ℝ)) :
    ∃ P Q : FacePartition k I V, P.Refines P₀ ∧ Q.Refines P ∧
      (∀ j e, Q.badMass e (E j e) (r P.size Q.size) (δ P.size) < δ P.size) ∧
      (∀ X, P.size X ≤ stabilizationBound (twoScaleStepBound k r δ M) t L) ∧
      (∀ X, Q.size X ≤ stabilizationBound (twoScaleStepBound k r δ M) t L) ∧
      Q.familyEnergy E - P.familyEnergy E ≤ ε * η ^ 2 ∧
      (∑ j, ∑ e : Face k I, ((densityChangeSet P Q e (E j e) η).card : ℝ) /
        Fintype.card (LocalVertices V e.val)) ≤ ε := by
  obtain ⟨P, Q, hP₀, hQP, hreg, hP, hQ, hgap⟩ :=
    P₀.exists_bounded_two_scale_face_regularity E r δ hδ hM ht (ε * η ^ 2) L hL
  exact ⟨P, Q, hP₀, hQP, hreg, hP, hQ, hgap,
    hQP.sum_family_densityChange_fraction_le_of_gap E hη hgap⟩

end FixedHost

/-- A uniform bound is chosen before the clusters, all prescribed initial
labels, and the entire finite family of actual edge sets. Fine regularity is
at the actual coarse size vector, with density preservation on the same output. -/
theorem exists_two_scale_density_bound (k : ℕ) (I : Type u)
    [Fintype I] [LinearOrder I] (c t₀ : ℕ)
    (r : (Face (k - 1) I → ℕ) → (Face (k - 1) I → ℕ) → ℕ)
    (δ : (Face (k - 1) I → ℕ) → ℝ) (hδ : ∀ a, 0 < δ a)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ t : ℕ, t₀ ≤ t ∧
      ∀ (V : I → Type v) [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
        (J : Type w) [Fintype J], Fintype.card J ≤ c →
        ∀ (P₀ : FacePartition k I V), (∀ X, P₀.size X ≤ t₀) →
        ∀ (E : J → ∀ e : Face k I, Finset (LocalVertices V e.val)),
        ∃ P Q : FacePartition k I V, P.Refines P₀ ∧ Q.Refines P ∧
          (∀ j e, Q.badMass e (E j e) (r P.size Q.size) (δ P.size) < δ P.size) ∧
          (∀ X, P.size X ≤ t) ∧ (∀ X, Q.size X ≤ t) ∧
          (∑ j, ∑ e : Face k I,
            ((densityChangeSet P Q e (E j e) η).card : ℝ) /
              Fintype.card (LocalVertices V e.val)) ≤ ε := by
  let M : ℝ := (c : ℝ) * Fintype.card (Face k I)
  let L := energyStepCount M (ε * η ^ 2)
  refine ⟨stabilizationBound (twoScaleStepBound k r δ M) t₀ L,
    le_stabilizationBound _ t₀ L, ?_⟩
  intro V _ _ J _ hJ P₀ hP₀ E
  have hJ' : (Fintype.card J : ℝ) ≤ c := by exact_mod_cast hJ
  have hM : (Fintype.card J : ℝ) * Fintype.card (Face k I) ≤ M :=
    mul_le_mul_of_nonneg_right hJ' (Nat.cast_nonneg _)
  obtain ⟨P, Q, hP₀', hQP, hreg, hP, hQ, _hgap, hchange⟩ :=
    P₀.exists_bounded_two_scale_density E r δ hδ hM hP₀ hη L
      (energyStepCount_spec M (mul_pos hε (sq_pos_of_pos hη)))
  exact ⟨P, Q, hP₀', hQP, hreg, hP, hQ, hchange⟩

end SingletonTransfer.Regularity.FacePartition
