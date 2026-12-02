module

public import SingletonTransfer.Weighted.SliceAssignments

/-!
# Coverage by assigned sets in coordinate slices

A root fiber may be concentrated on a whole independent set of colors in
one coordinate. These literal set cylinders replace singleton slices;
all discarded mass is charged to unassigned fibers or their actual leaks.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.WeightedKernel

open scoped BigOperators

universe u v w
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
  {X : ι → Type v} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
  {Y : Type w} [DecidableEq Y]

attribute [local instance] Classical.propDecidable

def assignedSets {Z : Type*} [Fintype Z] (assign : Z → Option (Σ i, X i))
    (S : Z → ∀ i, Finset (X i)) (i : ι) : Finset (X i) :=
  (assignedRoots assign i).biUnion fun z => S z i

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (X i)] in
theorem subset_assignedSets {Z : Type*} [Fintype Z] (assign : Z → Option (Σ i, X i))
    (S : Z → ∀ i, Finset (X i)) {z : Z} {i : ι} {a : X i}
    (hz : assign z = some ⟨i, a⟩) : S z i ⊆ assignedSets assign S i := by
  intro x hx
  exact Finset.mem_biUnion.mpr ⟨z, (mem_assignedRoots assign i z).mpr ⟨a, hz⟩, hx⟩

theorem coordinateSliceUnion_mass_ge_of_set_assignment {μ : ∀ i, X i → ℝ}
    (hμ : ∀ i, Palette.IsProbabilityWeight (μ i))
    (H : (∀ i, X i) → Y) (R : Finset Y)
    (assign : R → Option (Σ i, X i)) (S : R → ∀ i, Finset (X i))
    {δ e : ℝ} {q : ℕ} (hδ : 0 ≤ δ) (he : 0 ≤ e) (hq : R.card ≤ q)
    (hnone : ∀ z : R, assign z = none →
      mass (piWeight μ) (Finset.univ.filter fun x => H x = z.val) ≤ δ)
    (hsome : ∀ (z : R) i a, assign z = some ⟨i, a⟩ →
      mass (piWeight μ) ((Finset.univ.filter fun x => H x = z.val).filter
        fun x => x i ∉ S z i) ≤ e) :
    1 - (mass (piWeight μ) (Finset.univ.filter fun x => H x ∉ R) +
      (q : ℝ) * (δ + e)) ≤ mass (piWeight μ) (coordinateSliceUnion (assignedSets assign S)) := by
  classical
  let C := coordinateSliceUnion (assignedSets assign S)
  let D := Finset.univ.filter fun x => H x ∉ R
  let F : R → Finset (∀ i, X i) := fun z => Finset.univ.filter fun x => H x = z.val
  let L : R → Finset (∀ i, X i) := fun z => F z \ C
  have hprob := isProbabilityWeight_pi hμ
  have hL (z : R) : mass (piWeight μ) (L z) ≤ δ + e := by
    cases hz : assign z with
    | none =>
      exact (mass_mono hprob.1 Finset.sdiff_subset).trans
        ((hnone z hz).trans (le_add_of_nonneg_right he))
    | some ia =>
      rcases ia with ⟨i, a⟩
      have hsub : L z ⊆ (F z).filter fun x => x i ∉ S z i := by
        intro x hx
        obtain ⟨hxF, hxC⟩ := Finset.mem_sdiff.mp hx
        refine Finset.mem_filter.mpr ⟨hxF, ?_⟩
        intro hxi
        apply hxC
        exact (mem_coordinateSliceUnion _ x).mpr
          ⟨i, subset_assignedSets assign S hz hxi⟩
      exact (mass_mono hprob.1 hsub).trans
        ((hsome z i a hz).trans (le_add_of_nonneg_left hδ))
  have hcover : Cᶜ ⊆ D ∪ Finset.univ.biUnion L := by
    intro x hx
    have hxC : x ∉ C := Finset.mem_compl.mp hx
    by_cases hxR : H x ∈ R
    · apply Finset.mem_union_right
      apply Finset.mem_biUnion.mpr
      refine ⟨⟨H x, hxR⟩, Finset.mem_univ _, Finset.mem_sdiff.mpr ⟨?_, hxC⟩⟩
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxR⟩)
  have hsum : (∑ z : R, mass (piWeight μ) (L z)) ≤ (q : ℝ) * (δ + e) := by
    calc
      _ ≤ ∑ _z : R, (δ + e) := Finset.sum_le_sum fun z _ => hL z
      _ = (R.card : ℝ) * (δ + e) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hq) (add_nonneg hδ he)
  have hbound : mass (piWeight μ) Cᶜ ≤ mass (piWeight μ) D + (q : ℝ) * (δ + e) :=
    (mass_mono hprob.1 hcover).trans ((mass_union_le hprob.1 _ _).trans
      (add_le_add le_rfl ((mass_biUnion_le hprob.1 Finset.univ L).trans hsum)))
  rw [mass_compl_eq_one_sub hprob C] at hbound
  change 1 - (mass (piWeight μ) D + (q : ℝ) * (δ + e)) ≤ mass (piWeight μ) C
  linarith only [hbound]

end SingletonTransfer.WeightedKernel
