module

public import SingletonTransfer.Regularity.FaceRefinement
public import SingletonTransfer.Regularity.RefinementEnergy

/-!
# Energy increments from face-compatible witness refinements

The refinement is carried out on shared codimension-one faces. Its actual
polyad profile determines each clique-union witness, so the general weighted
energy identity applies without splitting whole vertex assignments directly.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.FacePartition

open WeightedKernel

universe u v

attribute [local instance] Classical.propDecidable

variable {k q : ℕ} {I : Type u} [LinearOrder I] {V : I → Type v}
  [∀ i, Fintype (V i)]

/-- Any shared-face refinement satisfies the exact polyad-energy identity. -/
theorem Refines.profile_energy_identity {P Q : FacePartition k I V}
    (hQP : Q.Refines P) (e : Face k I) {μ : LocalVertices V e.val → ℝ}
    (hμ : ∀ a, 0 ≤ μ a) (f : LocalVertices V e.val → ℝ) :
    partitionEnergy μ (Q.profile e) f - partitionEnergy μ (P.profile e) f =
      normSq μ (fun a => conditionalAverage μ (Q.profile e) f a -
        conditionalAverage μ (P.profile e) f a) :=
  partitionEnergy_refinement_identity hμ _ _ f (hQP.profile_factors e)

theorem Refines.profile_energy_mono {P Q : FacePartition k I V}
    (hQP : Q.Refines P) (e : Face k I) {μ : LocalVertices V e.val → ℝ}
    (hμ : ∀ a, 0 ≤ μ a) (f : LocalVertices V e.val → ℝ) :
    partitionEnergy μ (P.profile e) f ≤ partitionEnergy μ (Q.profile e) f :=
  partitionEnergy_mono hμ _ _ f (hQP.profile_factors e)

variable (P : FacePartition k I V)

/-- The real-valued indicator of an actual clique-union witness is constant
on each refined polyad. -/
theorem witnessUnion_indicator_factors_profile
    (S : ∀ X : Face (k - 1) I, Fin q → Finset (LocalVertices V X.val))
    (e : Face k I) :
    (indicator (witnessUnion S e)).FactorsThrough
      ((P.refineWitnesses S).profile e) := by
  intro a b h
  have hm := decide_eq_decide.mp (P.witnessUnion_membership_factors S e h)
  by_cases ha : a ∈ witnessUnion S e
  · simp [indicator, ha, hm.mp ha]
  · have hb : b ∉ witnessUnion S e := fun hb => ha (hm.mpr hb)
    simp [indicator, ha, hb]

/-- A selected subfamily of concatenated witnesses is measurable in the
refinement carrying all of their face-membership bits. -/
theorem witnessUnion_reindex_indicator_factors_profile
    (S : ∀ X : Face (k - 1) I, Fin q → Finset (LocalVertices V X.val))
    {r : ℕ} (σ : Fin r → Fin q) (e : Face k I) :
    (indicator (witnessUnion (fun X j => S X (σ j)) e)).FactorsThrough
      ((P.refineWitnesses S).profile e) := by
  intro a b h
  have hm := decide_eq_decide.mp (P.witnessUnion_reindex_membership_factors S σ e h)
  by_cases ha : a ∈ witnessUnion (fun X j => S X (σ j)) e
  · simp [indicator, ha, hm.mp ha]
  · have hb : b ∉ witnessUnion (fun X j => S X (σ j)) e := fun hb => ha (hm.mpr hb)
    simp [indicator, ha, hb]

/-- A witness restricted to one old polyad is also measurable in the
same shared-face refinement. -/
theorem witnessUnion_inter_cell_indicator_factors_profile
    (S : ∀ X : Face (k - 1) I, Fin q → Finset (LocalVertices V X.val))
    (e : Face k I) (p : P.Profile e) :
    (indicator (witnessUnion S e ∩ P.cell e p)).FactorsThrough
      ((P.refineWitnesses S).profile e) := by
  intro a b h
  have hm := decide_eq_decide.mp (P.witnessUnion_membership_factors S e h)
  have hp := P.profile_refines S e h
  simp only [indicator, Finset.mem_inter, mem_cell, hm, hp]

/-- The squared witness discrepancy is paid for by the actual polyad-energy
increment, with its exact witness-mass factor. -/
theorem witnessUnion_discrepancy_sq_le_increment_mul_mass
    (S : ∀ X : Face (k - 1) I, Fin q → Finset (LocalVertices V X.val))
    (e : Face k I) {μ : LocalVertices V e.val → ℝ}
    (hμ : ∀ a, 0 ≤ μ a) (f : LocalVertices V e.val → ℝ) :
    inner μ (fun a => f a - conditionalAverage μ (P.profile e) f a)
        (indicator (witnessUnion S e)) ^ 2 ≤
      (partitionEnergy μ ((P.refineWitnesses S).profile e) f -
        partitionEnergy μ (P.profile e) f) * mass μ (witnessUnion S e) := by
  simpa only [normSq_indicator] using
    test_discrepancy_sq_le_increment hμ (P.profile e)
      ((P.refineWitnesses S).profile e) f (indicator (witnessUnion S e))
      (P.profile_refines S e) (P.witnessUnion_indicator_factors_profile S e)

/-- A positive-discrepancy witness forces energy growth through a genuine
face partition, with no empty labels introduced by the refinement. -/
theorem witnessUnion_energy_increment
    (S : ∀ X : Face (k - 1) I, Fin q → Finset (LocalVertices V X.val))
    (e : Face k I) {μ : LocalVertices V e.val → ℝ}
    (hμ : Palette.IsProbabilityWeight μ) (f : LocalVertices V e.val → ℝ)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hS : ε ≤ |inner μ (fun a => f a - conditionalAverage μ (P.profile e) f a)
      (indicator (witnessUnion S e))|) :
    partitionEnergy μ (P.profile e) f + ε ^ 2 ≤
      partitionEnergy μ ((P.refineWitnesses S).profile e) f := by
  have h := P.witnessUnion_discrepancy_sq_le_increment_mul_mass S e hμ.1 f
  have he := (P.refineWitnesses_refines S).profile_energy_mono e hμ.1 f
  have hmass := mass_le_one hμ (witnessUnion S e)
  have hprod := mul_le_of_le_one_right (sub_nonneg.mpr he) hmass
  have hsq := (sq_le_sq₀ hε (abs_nonneg _)).mpr hS
  rw [sq_abs] at hsq
  linarith

end SingletonTransfer.Regularity.FacePartition
