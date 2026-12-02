module

public import SingletonTransfer.Regularity.EquitableProfileCounts
public import SingletonTransfer.Regularity.ComplexProfileRestriction
public import SingletonTransfer.Regularity.UniformCells
public import SingletonTransfer.Regularity.FaceTestCount

/-!
# Actual boundary volumes from global profile counts

Each outside slice of a global profile lies in its local relation. Cancelling
the positive number of outside assignments therefore transfers a global
relative volume bound to every local relation and lower boundary. A realized
local profile extends to an actual global assignment, so the same estimate
applies to every nonempty fibre of the local lower-profile label map.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open scoped BigOperators
open PartiteComplex

universe u v

attribute [local instance] Classical.propDecidable

variable {I : Type u} [Fintype I] {V : I → Type v}
  [∀ i, Fintype (V i)] {s : ℕ} {a : ℕ → ℕ}

/-- Each outside slice of a complete profile satisfies its local relation. -/
theorem assignment_fiber_subset_relation (P : Labeling V s a)
    (p : Profile I s a) (X : Finset I)
    (b : LocalVertices V (Finset.univ \ X)) :
    LocalVertices.fiber (fiber P p) X b ⊆ relation P p X := by
  intro x hx
  have hprofile := (mem_fiber P p _).mp ((LocalVertices.mem_fiber _ X b x).mp hx)
  apply (mem_relation P p X x).mpr
  intro Y hYX
  have h := congrFun hprofile Y
  change P.label Y (LocalVertices.globalRestrict (LocalVertices.joinGlobal X x b) Y.val) = p Y at h
  rwa [LocalVertices.globalRestrict_joinGlobal_of_subset hYX] at h

/-- A local relation can have at most one full outside factor of extensions. -/
theorem card_fiber_le_relation_mul_outside (P : Labeling V s a)
    (p : Profile I s a) (X : Finset I) :
    (fiber P p).card ≤ (relation P p X).card *
      Fintype.card (LocalVertices V (Finset.univ \ X)) := by
  calc
    _ = ∑ b : LocalVertices V (Finset.univ \ X),
        (LocalVertices.fiber (fiber P p) X b).card :=
      (LocalVertices.sum_card_fiber (fiber P p) X).symm
    _ ≤ ∑ _b : LocalVertices V (Finset.univ \ X), (relation P p X).card :=
      Finset.sum_le_sum fun b _ => Finset.card_le_card
        (assignment_fiber_subset_relation P p X b)
    _ = _ := by simp [Nat.mul_comm]

variable [∀ i, Nonempty (V i)]

/-- A global profile's relative lower bound holds on every local relation. -/
theorem relation_volume_of_fiber_volume (P : Labeling V s a)
    (p : Profile I s a) (X : Finset I) {ρ : ℝ}
    (hvolume : ρ * (Fintype.card (∀ i, V i) : ℝ) ≤ (fiber P p).card) :
    ρ * (Fintype.card (LocalVertices V X) : ℝ) ≤ (relation P p X).card := by
  have hupper : ((fiber P p).card : ℝ) ≤ (relation P p X).card *
      (Fintype.card (LocalVertices V (Finset.univ \ X)) : ℝ) := by
    exact_mod_cast card_fiber_le_relation_mul_outside P p X
  have houtside : (0 : ℝ) < Fintype.card (LocalVertices V (Finset.univ \ X)) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have h := hvolume.trans hupper
  rw [LocalVertices.card_global_eq_mul (V := V) X, Nat.cast_mul, ← mul_assoc] at h
  exact (mul_le_mul_iff_left₀ houtside).mp h

/-- Coherence transfers the same lower bound to the actual lower boundary. -/
theorem lowerDomain_volume_of_fiber_volume (P : Labeling V s a)
    (p : Profile I s a) (X : Finset I) {ρ : ℝ}
    (hvolume : ρ * (Fintype.card (∀ i, V i) : ℝ) ≤ (fiber P p).card) :
    ρ * (Fintype.card (LocalVertices V X) : ℝ) ≤
      (lowerDomain (relation P p) X).card := by
  refine (relation_volume_of_fiber_volume P p X hvolume).trans ?_
  exact_mod_cast Finset.card_le_card (relation_coherent P p X)

/-- A realized local profile is the restriction of an actual global profile. -/
theorem exists_global_profile_of_local_fiber_nonempty (P : Labeling V s a)
    (X : Finset I) (p : Profile X s a) (hp : (fiber (P.restrict X) p).Nonempty) :
    ∃ g : ∀ i, V i, restrictProfile (ofAssignment P g) X = p := by
  obtain ⟨x, hx⟩ := hp
  let b : LocalVertices V (Finset.univ \ X) := Classical.arbitrary _
  refine ⟨LocalVertices.joinGlobal X x b, ?_⟩
  rw [← ofAssignment_restrict, LocalVertices.globalRestrict_joinGlobal_left]
  exact (mem_fiber (P.restrict X) p x).mp hx

omit [∀ i, Nonempty (V i)] in
/-- The actual local-profile label fibre is precisely the local profile fibre. -/
theorem local_labelCell_eq_fiber (P : Labeling V s a) (X : Finset I)
    (p : Profile X s a) :
    labelCell (ofAssignment (P.restrict X)) p = fiber (P.restrict X) p := by
  ext x
  simp only [mem_labelCell, mem_fiber]

/-- A common bound on global profiles transfers to every realized local profile. -/
theorem local_fiber_volume_of_fiber_volumes (P : Labeling V s a)
    (X : Finset I) {ρ : ℝ}
    (hvolume : ∀ p : Profile I s a,
      ρ * (Fintype.card (∀ i, V i) : ℝ) ≤ (fiber P p).card)
    (p : Profile X s a) (hp : (fiber (P.restrict X) p).Nonempty) :
    ρ * (Fintype.card (LocalVertices V X) : ℝ) ≤ (fiber (P.restrict X) p).card := by
  obtain ⟨g, hg⟩ := exists_global_profile_of_local_fiber_nonempty P X p hp
  rw [← hg, fiber_restrict_eq_relation]
  exact relation_volume_of_fiber_volume P (ofAssignment P g) X (hvolume _)

variable [LinearOrder I]

/-- Global regular-cell counting supplies a uniform local relation volume. -/
theorem relation_volume_of_regularCells
    (P : Labeling V s a) (q : Finset I → ℕ) (δ : ℕ → ℝ)
    (ha1 : a 1 = 1) (ha : ∀ j ∈ Finset.Icc 2 s, 0 < a j)
    (hq : ∀ X : Finset I, 2 ≤ X.card → X.card ≤ s → 0 < q X)
    (hδ : ∀ j ∈ Finset.Icc 2 s, 0 ≤ δ j) (hreg : RegularCells P q δ)
    {σ : ℝ} (hσ : σ < 1)
    (hbudget : (∑ j ∈ Finset.Icc 2 s, ((Fintype.card I).choose j : ℝ) * δ j) ≤
      σ / Fintype.card (Profile I s a))
    (p : Profile I s a) (X : Finset I) :
    ((1 - σ) / Fintype.card (Profile I s a)) *
      (Fintype.card (LocalVertices V X) : ℝ) ≤ (relation P p X).card := by
  apply relation_volume_of_fiber_volume P p X
  have h := (card_fiber_relative_bounds_of_regularCells
    P q δ ha1 ha hq hδ hreg hσ hbudget p).1
  convert h using 1
  ring

/-- Every actual lower boundary has the same uniform relative lower bound. -/
theorem lowerDomain_volume_of_regularCells
    (P : Labeling V s a) (q : Finset I → ℕ) (δ : ℕ → ℝ)
    (ha1 : a 1 = 1) (ha : ∀ j ∈ Finset.Icc 2 s, 0 < a j)
    (hq : ∀ X : Finset I, 2 ≤ X.card → X.card ≤ s → 0 < q X)
    (hδ : ∀ j ∈ Finset.Icc 2 s, 0 ≤ δ j) (hreg : RegularCells P q δ)
    {σ : ℝ} (hσ : σ < 1)
    (hbudget : (∑ j ∈ Finset.Icc 2 s, ((Fintype.card I).choose j : ℝ) * δ j) ≤
      σ / Fintype.card (Profile I s a))
    (p : Profile I s a) (X : Finset I) :
    ((1 - σ) / Fintype.card (Profile I s a)) *
      (Fintype.card (LocalVertices V X) : ℝ) ≤ (lowerDomain (relation P p) X).card := by
  refine (relation_volume_of_regularCells P q δ ha1 ha hq hδ hreg hσ hbudget p X).trans ?_
  exact_mod_cast Finset.card_le_card (relation_coherent P p X)

/-- A nonempty local-profile fibre inherits the global regular-cell volume bound. -/
theorem local_fiber_volume_of_regularCells
    (P : Labeling V s a) (q : Finset I → ℕ) (δ : ℕ → ℝ)
    (ha1 : a 1 = 1) (ha : ∀ j ∈ Finset.Icc 2 s, 0 < a j)
    (hq : ∀ X : Finset I, 2 ≤ X.card → X.card ≤ s → 0 < q X)
    (hδ : ∀ j ∈ Finset.Icc 2 s, 0 ≤ δ j) (hreg : RegularCells P q δ)
    {σ : ℝ} (hσ : σ < 1)
    (hbudget : (∑ j ∈ Finset.Icc 2 s, ((Fintype.card I).choose j : ℝ) * δ j) ≤
      σ / Fintype.card (Profile I s a))
    (X : Finset I) (p : Profile X s a) (hp : (fiber (P.restrict X) p).Nonempty) :
    ((1 - σ) / Fintype.card (Profile I s a)) *
      (Fintype.card (LocalVertices V X) : ℝ) ≤ (fiber (P.restrict X) p).card := by
  apply local_fiber_volume_of_fiber_volumes P X (p := p) (hp := hp)
  intro p
  have h := (card_fiber_relative_bounds_of_regularCells
    P q δ ha1 ha hq hδ hreg hσ hbudget p).1
  convert h using 1
  ring

/-- The local lower-profile labels have large actual fibres whenever realized. -/
theorem local_labelCell_volume_of_regularCells
    (P : Labeling V s a) (q : Finset I → ℕ) (δ : ℕ → ℝ)
    (ha1 : a 1 = 1) (ha : ∀ j ∈ Finset.Icc 2 s, 0 < a j)
    (hq : ∀ X : Finset I, 2 ≤ X.card → X.card ≤ s → 0 < q X)
    (hδ : ∀ j ∈ Finset.Icc 2 s, 0 ≤ δ j) (hreg : RegularCells P q δ)
    {σ : ℝ} (hσ : σ < 1)
    (hbudget : (∑ j ∈ Finset.Icc 2 s, ((Fintype.card I).choose j : ℝ) * δ j) ≤
      σ / Fintype.card (Profile I s a))
    (X : Finset I) (p : Profile X s a)
    (hp : (labelCell (ofAssignment (P.restrict X)) p).Nonempty) :
    ((1 - σ) / Fintype.card (Profile I s a)) *
      (Fintype.card (LocalVertices V X) : ℝ) ≤
        (labelCell (ofAssignment (P.restrict X)) p).card := by
  rw [local_labelCell_eq_fiber] at hp ⊢
  exact local_fiber_volume_of_regularCells P q δ ha1 ha hq hδ hreg hσ hbudget X p hp

/-- Equal cluster orders convert the local relative bound into the precise
power needed by the uniform equitable splitting theorem. -/
theorem local_labelCell_volume_pow_of_regularCells
    (P : Labeling V s a) (q : Finset I → ℕ) (δ : ℕ → ℝ)
    (ha1 : a 1 = 1) (ha : ∀ j ∈ Finset.Icc 2 s, 0 < a j)
    (hq : ∀ X : Finset I, 2 ≤ X.card → X.card ≤ s → 0 < q X)
    (hδ : ∀ j ∈ Finset.Icc 2 s, 0 ≤ δ j) (hreg : RegularCells P q δ)
    {σ : ℝ} (hσ : σ < 1)
    (hbudget : (∑ j ∈ Finset.Icc 2 s, ((Fintype.card I).choose j : ℝ) * δ j) ≤
      σ / Fintype.card (Profile I s a))
    {n : ℕ} (hsize : ∀ i, Fintype.card (V i) = n)
    (X : Finset I) (p : Profile X s a)
    (hp : (labelCell (ofAssignment (P.restrict X)) p).Nonempty) :
    ((1 - σ) / Fintype.card (Profile I s a)) * (n : ℝ) ^ X.card ≤
      (labelCell (ofAssignment (P.restrict X)) p).card := by
  have h := local_labelCell_volume_of_regularCells
    P q δ ha1 ha hq hδ hreg hσ hbudget X p hp
  rw [LocalVertices.card_eq_pow hsize X, Nat.cast_pow] at h
  exact h

end SingletonTransfer.Regularity.ComplexPartition
