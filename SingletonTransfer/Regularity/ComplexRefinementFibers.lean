module

public import SingletonTransfer.Regularity.ComplexRefinement

/-!
# Exact aggregation across multilayer refinements

Every coarse profile fiber is the disjoint union of the realized fine
profile fibers that induce it. The formulas retain empty coarse fibers
and count any prescribed actual subset, without equal-volume assumptions.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open scoped BigOperators

universe u v

attribute [local instance] Classical.propDecidable

variable {I : Type u} [Fintype I] {V : I → Type v}
  {s : ℕ} {a b : ℕ → ℕ} [∀ i, Fintype (V i)]

/-- The realized fine profiles above one specified old profile. -/
def Labeling.Refines.profilesAbove {P : Labeling V s a} {Q : Labeling V s b}
    (hQP : Q.Refines P) (p : Profile I s a) :
    Finset (Set.range (ofAssignment Q)) :=
  Finset.univ.filter fun q => hQP.coarseProfile q = p

@[simp] theorem Labeling.Refines.mem_profilesAbove {P : Labeling V s a}
    {Q : Labeling V s b} (hQP : Q.Refines P) (p : Profile I s a)
    (q : Set.range (ofAssignment Q)) :
    q ∈ hQP.profilesAbove p ↔ hQP.coarseProfile q = p := by
  simp only [profilesAbove, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Exact disjoint-fiber aggregation, including an unrealized old profile. -/
theorem Labeling.Refines.biUnion_fiber_eq {P : Labeling V s a}
    {Q : Labeling V s b} (hQP : Q.Refines P) (p : Profile I s a) :
    (hQP.profilesAbove p).biUnion (fun q => fiber Q q.val) = fiber P p := by
  ext x
  rw [Finset.mem_biUnion, mem_fiber]
  constructor
  · rintro ⟨q, hq, hx⟩
    have hp := (hQP.mem_profilesAbove p q).mp hq
    exact (hQP.coarseProfile_eq q ((mem_fiber Q _ x).mp hx)).symm.trans hp
  · intro hx
    refine ⟨⟨ofAssignment Q x, ⟨x, rfl⟩⟩, ?_, (mem_fiber Q _ x).mpr rfl⟩
    rw [hQP.mem_profilesAbove, hQP.coarseProfile_ofAssignment]
    exact hx

/-- Coarse fiber counts equal the sum of their actual fine fiber counts. -/
theorem Labeling.Refines.sum_card_fiber_eq {P : Labeling V s a}
    {Q : Labeling V s b} (hQP : Q.Refines P) (p : Profile I s a) :
    ∑ q ∈ hQP.profilesAbove p, (fiber Q q.val).card = (fiber P p).card := by
  rw [← hQP.biUnion_fiber_eq p]
  symm
  apply Finset.card_biUnion
  intro q _ r _ hqr
  exact fibers_disjoint Q (fun h => hqr (Subtype.ext h))

theorem Labeling.Refines.sum_cast_card_fiber_eq {P : Labeling V s a}
    {Q : Labeling V s b} (hQP : Q.Refines P) (p : Profile I s a) :
    ∑ q ∈ hQP.profilesAbove p, ((fiber Q q.val).card : ℝ) =
      ((fiber P p).card : ℝ) := by
  exact_mod_cast hQP.sum_card_fiber_eq p

/-- Intersecting with any actual set preserves the same decomposition. -/
theorem Labeling.Refines.biUnion_inter_fiber_eq {P : Labeling V s a}
    {Q : Labeling V s b} (hQP : Q.Refines P) (p : Profile I s a)
    (A : Finset (∀ i, V i)) :
    (hQP.profilesAbove p).biUnion (fun q => A ∩ fiber Q q.val) =
      A ∩ fiber P p := by
  ext x
  rw [Finset.mem_biUnion, Finset.mem_inter]
  constructor
  · rintro ⟨q, hq, hx⟩
    refine ⟨(Finset.mem_inter.mp hx).1, ?_⟩
    rw [← hQP.biUnion_fiber_eq p]
    exact Finset.mem_biUnion.mpr ⟨q, hq, (Finset.mem_inter.mp hx).2⟩
  · rintro ⟨hxA, hxP⟩
    rw [← hQP.biUnion_fiber_eq p] at hxP
    obtain ⟨q, hq, hxQ⟩ := Finset.mem_biUnion.mp hxP
    exact ⟨q, hq, Finset.mem_inter.mpr ⟨hxA, hxQ⟩⟩

/-- Exact edge or exceptional-set aggregation across the refinement. -/
theorem Labeling.Refines.sum_card_inter_fiber_eq {P : Labeling V s a}
    {Q : Labeling V s b} (hQP : Q.Refines P) (p : Profile I s a)
    (A : Finset (∀ i, V i)) :
    ∑ q ∈ hQP.profilesAbove p, (A ∩ fiber Q q.val).card =
      (A ∩ fiber P p).card := by
  rw [← hQP.biUnion_inter_fiber_eq p A]
  symm
  apply Finset.card_biUnion
  intro q _ r _ hqr
  exact (fibers_disjoint Q (fun h => hqr (Subtype.ext h))).mono
    Finset.inter_subset_right Finset.inter_subset_right

theorem Labeling.Refines.sum_cast_card_inter_fiber_eq {P : Labeling V s a}
    {Q : Labeling V s b} (hQP : Q.Refines P) (p : Profile I s a)
    (A : Finset (∀ i, V i)) :
    ∑ q ∈ hQP.profilesAbove p, ((A ∩ fiber Q q.val).card : ℝ) =
      ((A ∩ fiber P p).card : ℝ) := by
  exact_mod_cast hQP.sum_card_inter_fiber_eq p A

/-- An old profile is realizable exactly when a realized new profile lies above it. -/
theorem Labeling.Refines.profilesAbove_nonempty_iff {P : Labeling V s a}
    {Q : Labeling V s b} (hQP : Q.Refines P) (p : Profile I s a) :
    (hQP.profilesAbove p).Nonempty ↔ (fiber P p).Nonempty := by
  constructor
  · rintro ⟨q, hq⟩
    obtain ⟨x, hx⟩ := q.property
    refine ⟨x, ?_⟩
    rw [← hQP.biUnion_fiber_eq p]
    exact Finset.mem_biUnion.mpr ⟨q, hq, (mem_fiber Q _ x).mpr hx⟩
  · rintro ⟨x, hx⟩
    rw [← hQP.biUnion_fiber_eq p] at hx
    obtain ⟨q, hq, _⟩ := Finset.mem_biUnion.mp hx
    exact ⟨q, hq⟩

end SingletonTransfer.Regularity.ComplexPartition
