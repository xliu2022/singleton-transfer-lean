module

public import SingletonTransfer.Regularity.FaceEnergyTransfer

/-!
# Density-change exceptions are unions of actual fine polyads

A shared-face refinement fixes both the old and new density on each fine
polyad. Thus the actual exceptional assignment set can be used directly as
a bad-profile set. The union and its cardinality are exact, even when some
formal profiles have empty fibers.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.FacePartition

open scoped BigOperators

universe u v

attribute [local instance] Classical.propDecidable

variable {k : ℕ} {I : Type u} [LinearOrder I] {V : I → Type v}
  [∀ i, Fintype (V i)]

/-- Only attained fine profiles of density-change assignments are marked bad. -/
def densityChangeProfiles (P Q : FacePartition k I V) (e : Face k I)
    (E : Finset (LocalVertices V e.val)) (η : ℝ) : Finset (Q.Profile e) :=
  (densityChangeSet P Q e E η).image (Q.profile e)

/-- Actual density-change membership is constant on every fine polyad. -/
theorem Refines.densityChange_mem_iff_of_profile_eq {P Q : FacePartition k I V}
    (hQP : Q.Refines P) (e : Face k I) (E : Finset (LocalVertices V e.val))
    (η : ℝ) {a b : LocalVertices V e.val} (hab : Q.profile e a = Q.profile e b) :
    a ∈ densityChangeSet P Q e E η ↔ b ∈ densityChangeSet P Q e E η := by
  simp only [mem_densityChangeSet, hab, hQP.profile_factors e hab]

/-- The fine profile measures the actual exceptional event. -/
theorem Refines.densityChange_membership_factors {P Q : FacePartition k I V}
    (hQP : Q.Refines P) (e : Face k I) (E : Finset (LocalVertices V e.val)) (η : ℝ) :
    (fun a => decide (a ∈ densityChangeSet P Q e E η)).FactorsThrough (Q.profile e) := by
  intro a b hab
  exact decide_eq_decide.mpr (hQP.densityChange_mem_iff_of_profile_eq e E η hab)

/-- A realized fine profile is bad exactly when its realizing assignment is bad. -/
theorem Refines.profile_mem_densityChangeProfiles_iff {P Q : FacePartition k I V}
    (hQP : Q.Refines P) (e : Face k I) (E : Finset (LocalVertices V e.val))
    (η : ℝ) (a : LocalVertices V e.val) :
    Q.profile e a ∈ densityChangeProfiles P Q e E η ↔ a ∈ densityChangeSet P Q e E η := by
  constructor
  · intro h
    obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp h
    exact (hQP.densityChange_mem_iff_of_profile_eq e E η hba).mp hb
  · intro ha
    exact Finset.mem_image.mpr ⟨a, ha, rfl⟩

/-- The exceptional assignment set is exactly the preimage of the bad fine profiles. -/
theorem Refines.densityChangeSet_eq_filter_profiles {P Q : FacePartition k I V}
    (hQP : Q.Refines P) (e : Face k I) (E : Finset (LocalVertices V e.val)) (η : ℝ) :
    densityChangeSet P Q e E η = Finset.univ.filter
      (fun a => Q.profile e a ∈ densityChangeProfiles P Q e E η) := by
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    hQP.profile_mem_densityChangeProfiles_iff]

/-- The same set is the disjoint union of all actual bad fine polyad cells. -/
theorem Refines.biUnion_densityChangeProfiles {P Q : FacePartition k I V}
    (hQP : Q.Refines P) (e : Face k I) (E : Finset (LocalVertices V e.val)) (η : ℝ) :
    (densityChangeProfiles P Q e E η).biUnion (Q.cell e) =
      densityChangeSet P Q e E η := by
  ext a
  simp only [Finset.mem_biUnion, mem_cell]
  constructor
  · rintro ⟨p, hp, hpa⟩
    rw [← hpa] at hp
    exact (hQP.profile_mem_densityChangeProfiles_iff e E η a).mp hp
  · intro ha
    exact ⟨Q.profile e a,
      (hQP.profile_mem_densityChangeProfiles_iff e E η a).mpr ha, rfl⟩

/-- Summing the actual bad-profile volumes counts each exceptional assignment once. -/
theorem Refines.sum_card_densityChangeProfiles {P Q : FacePartition k I V}
    (hQP : Q.Refines P) (e : Face k I) (E : Finset (LocalVertices V e.val)) (η : ℝ) :
    (∑ p ∈ densityChangeProfiles P Q e E η, (Q.cell e p).card) =
      (densityChangeSet P Q e E η).card := by
  rw [hQP.densityChangeSet_eq_filter_profiles e E η]
  exact Finset.sum_card_fiberwise_eq_card_filter Finset.univ
    (densityChangeProfiles P Q e E η) (Q.profile e)

/-- Outside the actual exception, both strict density inequalities hold. -/
theorem density_bounds_of_not_mem_densityChangeSet (P Q : FacePartition k I V)
    (e : Face k I) (E : Finset (LocalVertices V e.val)) (η : ℝ)
    {a : LocalVertices V e.val} (ha : a ∉ densityChangeSet P Q e E η) :
    relativeDensity E (P.cell e (P.profile e a)) - η <
        relativeDensity E (Q.cell e (Q.profile e a)) ∧
      relativeDensity E (Q.cell e (Q.profile e a)) <
        relativeDensity E (P.cell e (P.profile e a)) + η := by
  rw [mem_densityChangeSet] at ha
  obtain ⟨hl, hu⟩ := abs_lt.mp (lt_of_not_ge ha)
  constructor <;> linarith

/-- Threshold losses are contained in the actual density-change exception. -/
theorem density_drop_subset_densityChangeSet (P Q : FacePartition k I V)
    (e : Face k I) (E : Finset (LocalVertices V e.val)) (d η : ℝ) :
    (Finset.univ.filter fun a =>
      d ≤ relativeDensity E (P.cell e (P.profile e a)) ∧
        relativeDensity E (Q.cell e (Q.profile e a)) < d - η) ⊆
      densityChangeSet P Q e E η := by
  intro a ha
  obtain ⟨hp, hq⟩ := (Finset.mem_filter.mp ha).2
  rw [mem_densityChangeSet]
  have h := neg_le_abs (relativeDensity E (Q.cell e (Q.profile e a)) -
    relativeDensity E (P.cell e (P.profile e a)))
  linarith

end SingletonTransfer.Regularity.FacePartition
