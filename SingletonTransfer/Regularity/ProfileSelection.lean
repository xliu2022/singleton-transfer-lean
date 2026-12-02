module

public import SingletonTransfer.Regularity.PolyadDensity

/-!
# Restricting actual clique domains to selected profiles

A union of profile fibers is an actual subset of the host assignments. Its
cells, dense profiles and irregular mass are inherited from the original
partition. All identities keep the original cell cardinalities.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.FacePartition

open scoped BigOperators

universe u v
variable {k : ℕ} {I : Type u} [LinearOrder I] {V : I → Type v}
  (P : FacePartition k I V)

attribute [local instance] Classical.propDecidable

/-- Keep exactly the actual assignments with one of the selected profiles. -/
def selectProfiles (e : Face k I) (Ω : Finset (LocalVertices V e.val))
    (A : Finset (P.Profile e)) : Finset (LocalVertices V e.val) :=
  Ω.filter fun x => P.profile e x ∈ A

@[simp] theorem mem_selectProfiles (e : Face k I)
    (Ω : Finset (LocalVertices V e.val)) (A : Finset (P.Profile e))
    (x : LocalVertices V e.val) :
    x ∈ P.selectProfiles e Ω A ↔ x ∈ Ω ∧ P.profile e x ∈ A :=
  Finset.mem_filter

theorem selectProfiles_subset (e : Face k I)
    (Ω : Finset (LocalVertices V e.val)) (A : Finset (P.Profile e)) :
    P.selectProfiles e Ω A ⊆ Ω := Finset.filter_subset _ _

theorem selectProfiles_mono (e : Face k I)
    {Ω H : Finset (LocalVertices V e.val)} (hH : H ⊆ Ω)
    (A : Finset (P.Profile e)) :
    P.selectProfiles e H A ⊆ P.selectProfiles e Ω A := by
  intro x hx
  exact Finset.mem_filter.mpr ⟨hH (Finset.mem_filter.mp hx).1,
    (Finset.mem_filter.mp hx).2⟩

theorem cellEdges_selectProfiles (e : Face k I)
    (Ω : Finset (LocalVertices V e.val)) (A : Finset (P.Profile e))
    (p : P.Profile e) :
    P.cellEdges e (P.selectProfiles e Ω A) p =
      if p ∈ A then P.cellEdges e Ω p else ∅ := by
  ext x
  by_cases hp : p ∈ A
  · simp only [hp, ite_true, cellEdges, Finset.mem_filter, mem_selectProfiles]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 ▸ hp⟩, h.2⟩⟩
  · simp only [hp, ite_false, cellEdges, Finset.mem_filter, mem_selectProfiles,
      Finset.notMem_empty, iff_false]
    rintro ⟨⟨_, hx⟩, heq⟩
    exact hp (heq ▸ hx)

/-- Selecting entire fibers simply selects the same reduced profiles. -/
theorem denseProfiles_selectProfiles (e : Face k I)
    (Ω H : Finset (LocalVertices V e.val)) (A : Finset (P.Profile e))
    (regular : P.Profile e → Prop) (τ : ℝ) :
    P.denseProfiles e (P.selectProfiles e Ω A) (P.selectProfiles e H A) regular τ =
      (P.denseProfiles e Ω H regular τ).filter (fun p => p ∈ A) := by
  ext p
  by_cases hp : p ∈ A
  · simp only [mem_denseProfiles, cellEdges_selectProfiles, hp, ite_true,
      Finset.mem_filter, and_true]
  · simp only [mem_denseProfiles, cellEdges_selectProfiles, hp, ite_false,
      Finset.card_empty, Nat.cast_zero, mul_zero, lt_self_iff_false,
      and_false, Finset.mem_filter]

/-- No selected union can have more irregular mass than the original domain. -/
theorem irregularMass_selectProfiles_le (e : Face k I)
    (Ω : Finset (LocalVertices V e.val)) (A : Finset (P.Profile e))
    (regular : P.Profile e → Prop) :
    P.irregularMass e (P.selectProfiles e Ω A) regular ≤
      P.irregularMass e Ω regular := by
  rw [P.irregularMass_eq_card, P.irregularMass_eq_card]
  exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _
    (P.selectProfiles_subset e Ω A))

/-- Actual volume is the sum of the selected fiber volumes. -/
theorem card_selectProfiles (e : Face k I)
    (Ω : Finset (LocalVertices V e.val)) (A : Finset (P.Profile e)) :
    (P.selectProfiles e Ω A).card = ∑ p ∈ A, (P.cellEdges e Ω p).card := by
  exact (Finset.sum_card_fiberwise_eq_card_filter Ω A (P.profile e)).symm

theorem cast_card_selectProfiles (e : Face k I)
    (Ω : Finset (LocalVertices V e.val)) (A : Finset (P.Profile e)) :
    ((P.selectProfiles e Ω A).card : ℝ) =
      ∑ p ∈ A, ((P.cellEdges e Ω p).card : ℝ) := by
  exact_mod_cast P.card_selectProfiles e Ω A

/-- Uniform lower and upper cell capacities give the corresponding exact
linear bounds for every selected union of profiles. -/
theorem selectProfiles_card_bounds (e : Face k I)
    (Ω : Finset (LocalVertices V e.val)) (A : Finset (P.Profile e))
    {L U : ℝ} (hb : ∀ p : P.Profile e,
      L ≤ ((P.cellEdges e Ω p).card : ℝ) ∧ ((P.cellEdges e Ω p).card : ℝ) ≤ U) :
    L * (A.card : ℝ) ≤ ((P.selectProfiles e Ω A).card : ℝ) ∧
      ((P.selectProfiles e Ω A).card : ℝ) ≤ U * (A.card : ℝ) := by
  rw [P.cast_card_selectProfiles]
  constructor
  · simpa only [Finset.sum_const, nsmul_eq_mul, mul_comm] using
      Finset.sum_le_sum (s := A) (fun p _ => (hb p).1)
  · simpa only [Finset.sum_const, nsmul_eq_mul, mul_comm] using
      Finset.sum_le_sum (s := A) (fun p _ => (hb p).2)

end SingletonTransfer.Regularity.FacePartition
