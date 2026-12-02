module

public import SingletonTransfer.Regularity.EquitableProfileCounts
public import SingletonTransfer.Regularity.BalancedProfileMass

/-!
# Extracting dense profiles from actual regular multilayer cells

The profile-volume hypotheses of finite mass selection are now obtained
from the proved complex counting theorem. An actual exceptional assignment
budget therefore controls the fraction of exceptional complete profiles.
The retained-density estimate includes the three losses explicitly.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open scoped BigOperators

universe u v

attribute [local instance] Classical.propDecidable

variable {I : Type u} [Fintype I] [LinearOrder I]
  {V : I → Type v} [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
  {s : ℕ} {a : ℕ → ℕ}

omit [LinearOrder I] [∀ i, Nonempty (V i)] in
/-- The generic finite mass fiber is the actual complete-profile fiber. -/
theorem profileMass_fiber_eq (P : Labeling V s a) (p : Profile I s a) :
    ProfileMass.fiber (ofAssignment P) Finset.univ p = fiber P p := by
  ext x
  simp only [ProfileMass.mem_fiber, mem_fiber, Finset.mem_univ, true_and]

omit [LinearOrder I] [∀ i, Nonempty (V i)] in
/-- Exceptional generic fibers count exactly the assignments with a bad profile. -/
theorem profileMass_preimage_eq (P : Labeling V s a) (B : Finset (Profile I s a)) :
    ProfileMass.preimage (ofAssignment P) Finset.univ B =
      Finset.univ.filter (fun x : ∀ i, V i => ofAssignment P x ∈ B) := by
  ext x
  simp only [ProfileMass.mem_preimage, Finset.mem_filter]

/-- A true exceptional-vertex mass bound yields an unweighted bad-profile
bound, with the minimum volume proved from local regularity. -/
theorem bad_profile_fraction_le_of_regularCells
    (P : Labeling V s a) (q : Finset I → ℕ) (δ : ℕ → ℝ)
    (ha1 : a 1 = 1) (ha : ∀ j ∈ Finset.Icc 2 s, 0 < a j)
    (hq : ∀ X : Finset I, 2 ≤ X.card → X.card ≤ s → 0 < q X)
    (hδ : ∀ j ∈ Finset.Icc 2 s, 0 ≤ δ j) (hreg : RegularCells P q δ)
    {σ η : ℝ} (hσ : σ < 1)
    (hbudget : (∑ j ∈ Finset.Icc 2 s, ((Fintype.card I).choose j : ℝ) * δ j) ≤
      σ / Fintype.card (Profile I s a))
    (B : Finset (Profile I s a))
    (hmass : ((Finset.univ.filter fun x : ∀ i, V i => ofAssignment P x ∈ B).card : ℝ) ≤
      η * Fintype.card (∀ i, V i)) :
    ProfileMass.fraction B ≤ η / (1 - σ) := by
  have hlower : ∀ p : Profile I s a,
      (1 - σ) * ((Finset.univ : Finset (∀ i, V i)).card : ℝ) /
          Fintype.card (Profile I s a) ≤
        (ProfileMass.fiber (ofAssignment P) Finset.univ p).card := by
    intro p
    simpa only [profileMass_fiber_eq, Finset.card_univ, mul_div_assoc] using
      (card_fiber_relative_bounds_of_regularCells
        P q δ ha1 ha hq hδ hreg hσ hbudget p).1
  have hm : ((ProfileMass.preimage (ofAssignment P) Finset.univ B).card : ℝ) ≤
      η * ((Finset.univ : Finset (∀ i, V i)).card : ℝ) := by
    rw [profileMass_preimage_eq, Finset.card_univ]
    exact hmass
  exact ProfileMass.fraction_le_of_mass_bound (ofAssignment P) Finset.univ B
    Finset.univ_nonempty hσ hlower hm

/-- The manuscript's profile-density loss follows from actual local
regularity, without a separate balanced-volume premise. -/
theorem density_le_retained_fraction_of_regularCells
    (P : Labeling V s a) (q : Finset I → ℕ) (δ : ℕ → ℝ)
    (ha1 : a 1 = 1) (ha : ∀ j ∈ Finset.Icc 2 s, 0 < a j)
    (hq : ∀ X : Finset I, 2 ≤ X.card → X.card ≤ s → 0 < q X)
    (hδ : ∀ j ∈ Finset.Icc 2 s, 0 ≤ δ j) (hreg : RegularCells P q δ)
    {σ τ : ℝ} (hσ0 : 0 ≤ σ) (hσ : σ < 1) (hτ : 0 ≤ τ)
    (hbudget : (∑ j ∈ Finset.Icc 2 s, ((Fintype.card I).choose j : ℝ) * δ j) ≤
      σ / Fintype.card (Profile I s a))
    (E : Finset (∀ i, V i)) (regular : Profile I s a → Prop) :
    (E.card : ℝ) / Fintype.card (∀ i, V i) ≤
      ProfileMass.fraction
        (ProfileMass.retainedProfiles (ofAssignment P) Finset.univ E regular τ) +
      σ + τ + (1 + σ) *
        ProfileMass.fraction (Finset.univ.filter fun p => ¬ regular p) := by
  have h := ProfileMass.density_le_retained_fraction (ofAssignment P)
    Finset.univ_nonempty (Finset.subset_univ E) regular hσ0 hτ (by
      intro p
      simpa only [profileMass_fiber_eq, Finset.card_univ, mul_div_assoc] using
        (card_fiber_relative_bounds_of_regularCells
          P q δ ha1 ha hq hδ hreg hσ hbudget p).2)
  simpa only [Finset.card_univ] using h

/-- An actual edge-density lower bound and bad-clique mass budget give a
lower bound on the fraction of retained regular dense profiles. -/
theorem retained_fraction_lower_of_regularCells
    (P : Labeling V s a) (q : Finset I → ℕ) (δ : ℕ → ℝ)
    (ha1 : a 1 = 1) (ha : ∀ j ∈ Finset.Icc 2 s, 0 < a j)
    (hq : ∀ X : Finset I, 2 ≤ X.card → X.card ≤ s → 0 < q X)
    (hδ : ∀ j ∈ Finset.Icc 2 s, 0 ≤ δ j) (hreg : RegularCells P q δ)
    {σ τ η D : ℝ} (hσ0 : 0 ≤ σ) (hσ : σ < 1) (hτ : 0 ≤ τ)
    (hbudget : (∑ j ∈ Finset.Icc 2 s, ((Fintype.card I).choose j : ℝ) * δ j) ≤
      σ / Fintype.card (Profile I s a))
    (E : Finset (∀ i, V i)) (regular : Profile I s a → Prop)
    (hdense : D * Fintype.card (∀ i, V i) ≤ (E.card : ℝ))
    (hmass : ((Finset.univ.filter fun x : ∀ i, V i => ¬ regular (ofAssignment P x)).card : ℝ) ≤
      η * Fintype.card (∀ i, V i)) :
    D - (σ + τ + (1 + σ) * (η / (1 - σ))) ≤
      ProfileMass.fraction
        (ProfileMass.retainedProfiles (ofAssignment P) Finset.univ E regular τ) := by
  have hbase := density_le_retained_fraction_of_regularCells
    P q δ ha1 ha hq hδ hreg hσ0 hσ hτ hbudget E regular
  have hb := bad_profile_fraction_le_of_regularCells
    P q δ ha1 ha hq hδ hreg hσ hbudget
    (Finset.univ.filter fun p => ¬ regular p) (by simpa only [Finset.mem_filter,
      Finset.mem_univ, true_and] using hmass)
  have hscale := mul_le_mul_of_nonneg_left hb (by linarith : 0 ≤ 1 + σ)
  have hN : (0 : ℝ) < Fintype.card (∀ i, V i) := Nat.cast_pos.mpr Fintype.card_pos
  have hD : D ≤ (E.card : ℝ) / Fintype.card (∀ i, V i) :=
    (le_div_iff₀ hN).mpr hdense
  linarith

end SingletonTransfer.Regularity.ComplexPartition
