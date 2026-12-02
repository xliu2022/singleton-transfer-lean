module

public import SingletonTransfer.Weighted.SetSections
public import Mathlib.Data.Finset.Sigma

/-!
# Finite assignments of roots to coordinate slices

An assignment records either no slice or one coordinate and color. The color
sets, root counts, coverage estimate, and grouped union bound below are all
computed from this finite assignment.
-/

@[expose] public section

namespace SingletonTransfer.WeightedKernel

open scoped BigOperators

universe u v w z

section Assignments

variable {ι : Type u} {X : ι → Type v} {Z : Type w}

noncomputable def assignedColors [∀ i, Fintype (X i)]
    (assign : Z → Option (Σ i, X i)) (i : ι) : Finset (X i) := by
  classical
  exact Finset.univ.filter (fun a => ∃ z, assign z = some ⟨i, a⟩)

noncomputable def assignedRoots [Fintype Z]
    (assign : Z → Option (Σ i, X i)) (i : ι) : Finset Z := by
  classical
  exact Finset.univ.filter (fun z => ∃ a, assign z = some ⟨i, a⟩)

@[simp] theorem mem_assignedColors [∀ i, Fintype (X i)]
    (assign : Z → Option (Σ i, X i)) (i : ι) (a : X i) :
    a ∈ assignedColors assign i ↔ ∃ z, assign z = some ⟨i, a⟩ := by
  classical
  simp [assignedColors]

@[simp] theorem mem_assignedRoots [Fintype Z]
    (assign : Z → Option (Σ i, X i)) (i : ι) (z : Z) :
    z ∈ assignedRoots assign i ↔ ∃ a, assign z = some ⟨i, a⟩ := by
  classical
  simp [assignedRoots]

theorem card_assignedColors_le [∀ i, Fintype (X i)] [Fintype Z]
    (assign : Z → Option (Σ i, X i)) (i : ι) :
    (assignedColors assign i).card ≤ (assignedRoots assign i).card := by
  classical
  let g : assignedColors assign i → assignedRoots assign i := fun a =>
    ⟨Classical.choose ((mem_assignedColors assign i a.val).mp a.property),
      (mem_assignedRoots assign i _).mpr
        ⟨a.val, Classical.choose_spec ((mem_assignedColors assign i a.val).mp a.property)⟩⟩
  apply Finset.card_le_card_of_injective (f := g)
  intro a b hab
  apply Subtype.ext
  have ha := Classical.choose_spec ((mem_assignedColors assign i a.val).mp a.property)
  have hb := Classical.choose_spec ((mem_assignedColors assign i b.val).mp b.property)
  have hz : assign (g a).val = assign (g b).val := congrArg (fun t => assign t.val) hab
  have hsome : (some ⟨i, a.val⟩ : Option (Σ i, X i)) = some ⟨i, b.val⟩ :=
    ha.symm.trans (hz.trans hb)
  simpa only [Option.some.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and] using hsome

theorem assignedRoots_disjoint [Fintype Z]
    (assign : Z → Option (Σ i, X i)) {i j : ι} (hij : i ≠ j) :
    Disjoint (assignedRoots assign i) (assignedRoots assign j) := by
  classical
  apply Finset.disjoint_left.mpr
  intro z hzi hzj
  obtain ⟨a, ha⟩ := (mem_assignedRoots assign i z).mp hzi
  obtain ⟨b, hb⟩ := (mem_assignedRoots assign j z).mp hzj
  exact hij (congrArg Sigma.fst (Option.some.inj (ha.symm.trans hb)))

theorem sum_card_assignedRoots_le [Fintype ι] [Fintype Z]
    (assign : Z → Option (Σ i, X i)) :
    (∑ i, (assignedRoots assign i).card) ≤ Fintype.card Z := by
  classical
  have hd : (↑(Finset.univ : Finset ι) : Set ι).PairwiseDisjoint (assignedRoots assign) := by
    intro i _ j _ hij
    exact assignedRoots_disjoint assign hij
  rw [← Finset.card_biUnion hd]
  exact Finset.card_le_univ _

theorem card_assignedRoots_le [Fintype Z]
    (assign : Z → Option (Σ i, X i)) (i : ι) :
    (assignedRoots assign i).card ≤ Fintype.card Z := Finset.card_le_univ _

end Assignments

section GroupedUnion

variable {A : Type u} {Z : Type v} [Fintype Z] [DecidableEq A] [DecidableEq Z]

/-- Bound a finite union by using one estimate on a selected group of roots
and another estimate on the remaining roots. -/
theorem mass_biUnion_le_of_split {μ : A → ℝ} (hμ : ∀ x, 0 ≤ μ x)
    (B : Z → Finset A) (s : Finset Z) {e ρ : ℝ}
    (hsmall : ∀ z ∈ s, mass μ (B z) ≤ e)
    (hother : ∀ z ∉ s, mass μ (B z) ≤ ρ) :
    mass μ (Finset.univ.biUnion B) ≤
      (s.card : ℝ) * e + ((Fintype.card Z : ℝ) - s.card) * ρ := by
  have hs : (∑ z ∈ s, mass μ (B z)) ≤ (s.card : ℝ) * e := by
    simpa only [Finset.sum_const, nsmul_eq_mul] using
      (Finset.sum_le_sum (fun z hz => hsmall z hz))
  have hc : (∑ z ∈ sᶜ, mass μ (B z)) ≤ ((sᶜ).card : ℝ) * ρ := by
    simpa only [Finset.sum_const, nsmul_eq_mul] using
      (Finset.sum_le_sum (fun z hz => hother z (Finset.mem_compl.mp hz)))
  have hcard : ((sᶜ).card : ℝ) = (Fintype.card Z : ℝ) - s.card := by
    rw [Finset.card_compl, Nat.cast_sub (Finset.card_le_univ s)]
  calc
    mass μ (Finset.univ.biUnion B) ≤ ∑ z, mass μ (B z) := mass_biUnion_le hμ _ _
    _ = (∑ z ∈ s, mass μ (B z)) + ∑ z ∈ sᶜ, mass μ (B z) :=
      (Finset.sum_add_sum_compl s (fun z => mass μ (B z))).symm
    _ ≤ (s.card : ℝ) * e + ((sᶜ).card : ℝ) * ρ := add_le_add hs hc
    _ = (s.card : ℝ) * e + ((Fintype.card Z : ℝ) - s.card) * ρ := by rw [hcard]

/-- If the selected group contains almost all of a root budget, the union has
mass at most `q * e + 4 * κ * q * ρ`. -/
theorem mass_biUnion_le_of_large_part {μ : A → ℝ} (hμ : ∀ x, 0 ≤ μ x)
    (B : Z → Finset A) (s : Finset Z) {e ρ q κ : ℝ}
    (he : 0 ≤ e) (hρ : 0 ≤ ρ) (hq : (Fintype.card Z : ℝ) ≤ q)
    (hs : (1 - 4 * κ) * q ≤ (s.card : ℝ))
    (hsmall : ∀ z ∈ s, mass μ (B z) ≤ e)
    (hother : ∀ z ∉ s, mass μ (B z) ≤ ρ) :
    mass μ (Finset.univ.biUnion B) ≤ q * e + 4 * κ * q * ρ := by
  have hsq : (s.card : ℝ) ≤ q :=
    (by exact_mod_cast Finset.card_le_univ s : (s.card : ℝ) ≤ Fintype.card Z).trans hq
  have hrest : (Fintype.card Z : ℝ) - s.card ≤ 4 * κ * q := by
    nlinarith only [hq, hs]
  exact (mass_biUnion_le_of_split hμ B s hsmall hother).trans
    (add_le_add (mul_le_mul_of_nonneg_right hsq he)
      (mul_le_mul_of_nonneg_right hrest hρ))

end GroupedUnion

section Coverage

variable {ι : Type u} {X : ι → Type v} {Y : Type w}
variable [Fintype ι] [DecidableEq ι] [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
variable [DecidableEq Y]

/-- Actual root fibres cover all points outside the data set. Once the
assigned slices are removed, each fibre has at most its specified error mass. -/
theorem coordinateSliceUnion_mass_ge_of_assignment {μ : ∀ i, X i → ℝ}
    (hμ : ∀ i, Palette.IsProbabilityWeight (μ i))
    (H : (∀ i, X i) → Y) (R : Finset Y)
    (assign : R → Option (Σ i, X i)) {δ e : ℝ} (hδ : 0 ≤ δ) (he : 0 ≤ e)
    (hnone : ∀ z : R, assign z = none →
      mass (piWeight μ) (Finset.univ.filter (fun x => H x = z.val)) ≤ δ)
    (hsome : ∀ (z : R) i a, assign z = some ⟨i, a⟩ →
      mass (piWeight μ) ((Finset.univ.filter (fun x => H x = z.val)).filter
        (fun x => x i ≠ a)) ≤ e) :
    1 - (mass (piWeight μ) (Finset.univ.filter (fun x => H x ∉ R)) +
      (R.card : ℝ) * (δ + e)) ≤
      mass (piWeight μ) (coordinateSliceUnion (assignedColors assign)) := by
  classical
  let C := coordinateSliceUnion (assignedColors assign)
  let D := Finset.univ.filter (fun x => H x ∉ R)
  let F : R → Finset (∀ i, X i) := fun z => Finset.univ.filter (fun x => H x = z.val)
  let L : R → Finset (∀ i, X i) := fun z => F z \ C
  have hprob := isProbabilityWeight_pi hμ
  have hL (z : R) : mass (piWeight μ) (L z) ≤ δ + e := by
    cases hz : assign z with
    | none =>
      exact (mass_mono hprob.1 Finset.sdiff_subset).trans
        ((hnone z hz).trans (le_add_of_nonneg_right he))
    | some ia =>
      rcases ia with ⟨i, a⟩
      have ha : a ∈ assignedColors assign i := (mem_assignedColors assign i a).mpr ⟨z, hz⟩
      have hsub : L z ⊆ (F z).filter (fun x => x i ≠ a) := by
        intro x hx
        obtain ⟨hxF, hxC⟩ := Finset.mem_sdiff.mp hx
        refine Finset.mem_filter.mpr ⟨hxF, ?_⟩
        intro hxa
        apply hxC
        exact (mem_coordinateSliceUnion (assignedColors assign) x).mpr
          ⟨i, hxa.symm ▸ ha⟩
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
    · apply Finset.mem_union_left
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxR⟩
  have hsum : (∑ z : R, mass (piWeight μ) (L z)) ≤ (R.card : ℝ) * (δ + e) := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul] using
      (Finset.sum_le_sum (s := Finset.univ) (fun z _ => hL z))
  have hbound : mass (piWeight μ) Cᶜ ≤ mass (piWeight μ) D + (R.card : ℝ) * (δ + e) :=
    (mass_mono hprob.1 hcover).trans ((mass_union_le hprob.1 _ _).trans
      (add_le_add le_rfl ((mass_biUnion_le hprob.1 Finset.univ L).trans hsum)))
  rw [mass_compl_eq_one_sub hprob C] at hbound
  change 1 - (mass (piWeight μ) D + (R.card : ℝ) * (δ + e)) ≤ mass (piWeight μ) C
  linarith only [hbound]

theorem coordinateSliceUnion_mass_ge_of_assignment_budget {μ : ∀ i, X i → ℝ}
    (hμ : ∀ i, Palette.IsProbabilityWeight (μ i))
    (H : (∀ i, X i) → Y) (R : Finset Y)
    (assign : R → Option (Σ i, X i)) {δ e : ℝ} {q : ℕ}
    (hδ : 0 ≤ δ) (he : 0 ≤ e) (hq : R.card ≤ q)
    (hnone : ∀ z : R, assign z = none →
      mass (piWeight μ) (Finset.univ.filter (fun x => H x = z.val)) ≤ δ)
    (hsome : ∀ (z : R) i a, assign z = some ⟨i, a⟩ →
      mass (piWeight μ) ((Finset.univ.filter (fun x => H x = z.val)).filter
        (fun x => x i ≠ a)) ≤ e) :
    1 - (mass (piWeight μ) (Finset.univ.filter (fun x => H x ∉ R)) +
      (q : ℝ) * (δ + e)) ≤
      mass (piWeight μ) (coordinateSliceUnion (assignedColors assign)) := by
  have hcount : (R.card : ℝ) * (δ + e) ≤ (q : ℝ) * (δ + e) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hq) (add_nonneg hδ he)
  have hcover := coordinateSliceUnion_mass_ge_of_assignment hμ H R assign hδ he hnone hsome
  linarith only [hcover, hcount]

end Coverage

end SingletonTransfer.WeightedKernel
