module

public import SingletonTransfer.Regularity.FamilyFaceRegularityCounts

/-!
# Regularizing every cell of an actual upper-face partition

An actual label map on each `k`-face may have a different number of labels.
Padding these label fibers to one common finite colour set allows the family
regularity theorem to choose one refinement of all shared `(k-1)`-faces.
The label fibers remain the actual prescribed upper cells. Their individual
and summed irregular masses are controlled by the same refinement.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.FacePartition

open scoped BigOperators

universe u v

attribute [local instance] Classical.propDecidable

section Cells

variable {k : ℕ} {I : Type u} [LinearOrder I]
  {V : I → Type v} [∀ i, Fintype (V i)]
  {a : Face k I → ℕ}

/-- Actual label fibers, padded by empty sets up to a common colour bound. -/
def paddedLabelCells (label : ∀ e : Face k I, LocalVertices V e.val → Fin (a e))
    (c : ℕ) (j : Fin c) (e : Face k I) : Finset (LocalVertices V e.val) :=
  Finset.univ.filter fun x => (label e x).val = j.val

omit [LinearOrder I] in
/-- At a valid index the padded family is precisely the original cell. -/
theorem paddedLabelCells_eq_labelCell
    (label : ∀ e : Face k I, LocalVertices V e.val → Fin (a e))
    {c : ℕ} (ha : ∀ e, a e ≤ c) (e : Face k I) (j : Fin (a e)) :
    paddedLabelCells label c ⟨j.val, j.is_lt.trans_le (ha e)⟩ e =
      labelCell (label e) j := by
  ext x
  simp only [paddedLabelCells, Finset.mem_filter, Finset.mem_univ, true_and,
    mem_labelCell, Fin.ext_iff]

omit [LinearOrder I] in
/-- Padding creates no additional upper cell. -/
theorem paddedLabelCells_eq_empty
    (label : ∀ e : Face k I, LocalVertices V e.val → Fin (a e))
    {c : ℕ} (j : Fin c) (e : Face k I) (hj : a e ≤ j.val) :
    paddedLabelCells label c j e = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have hx' := (Finset.mem_filter.mp hx).2
  exact (not_lt_of_ge hj) (hx' ▸ (label e x).is_lt)

/-- Individual actual cell bounds imply the summed bound, including an
empty label set and without requiring labels to be attained. -/
theorem sum_cell_badMass_le (P : FacePartition k I V)
    (label : ∀ e : Face k I, LocalVertices V e.val → Fin (a e))
    {c q : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (ha : ∀ e, a e ≤ c)
    (hgood : ∀ e j, P.badMass e (labelCell (label e) j) q δ < δ) (e : Face k I) :
    (∑ j : Fin (a e), P.badMass e (labelCell (label e) j) q δ) ≤ (c : ℝ) * δ := by
  calc
    _ ≤ ∑ _j : Fin (a e), δ := Finset.sum_le_sum (fun j _ => (hgood e j).le)
    _ = (a e : ℝ) * δ := by simp
    _ ≤ (c : ℝ) * δ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast ha e) hδ

end Cells

section Bounded

variable {k : ℕ} {I : Type u} [Fintype I] [LinearOrder I]
  {V : I → Type v} [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]

/-- One actual lower-face refinement simultaneously regularizes every
prescribed upper cell. The conclusion includes the summed bad-mass budget. -/
theorem exists_bounded_cell_family_regularity (P : FacePartition k I V)
    (a : Face k I → ℕ)
    (label : ∀ e : Face k I, LocalVertices V e.val → Fin (a e))
    {c : ℕ} (ha : ∀ e, a e ≤ c)
    (r : (Face (k - 1) I → ℕ) → ℕ) {δ : ℝ} (hδ : 0 < δ) {t : ℕ}
    (ht : ∀ X, P.size X ≤ t) (L : ℕ)
    (hL : (c : ℝ) * Fintype.card (Face k I) < δ ^ 4 * (L : ℝ)) :
    ∃ Q : FacePartition k I V, Q.Refines P ∧
      (∀ X, Q.size X ≤ scheduledFaceRefinementBound k r t L) ∧
      (∀ e j, Q.badMass e (labelCell (label e) j) (r Q.size) δ < δ) ∧
      ∀ e, (∑ j : Fin (a e), Q.badMass e (labelCell (label e) j) (r Q.size) δ) ≤
        (c : ℝ) * δ := by
  obtain ⟨Q, hQP, hsize, hgood⟩ :=
    P.exists_bounded_family_face_regularity (paddedLabelCells label c) r hδ ht L
      (by simpa only [Fintype.card_fin] using hL)
  have hcells : ∀ e j, Q.badMass e (labelCell (label e) j) (r Q.size) δ < δ := by
    intro e j
    have h := hgood ⟨j.val, j.is_lt.trans_le (ha e)⟩ e
    rw [paddedLabelCells_eq_labelCell label ha e j] at h
    exact h
  exact ⟨Q, hQP, hsize, hcells,
    fun e => Q.sum_cell_badMass_le label hδ.le ha hcells e⟩

/-- The same layer-to-layer result measured by actual bad assignment
counts, both for each upper cell and after summing over its labels. -/
theorem exists_bounded_cell_family_regularity_counts (P : FacePartition k I V)
    (a : Face k I → ℕ)
    (label : ∀ e : Face k I, LocalVertices V e.val → Fin (a e))
    {c : ℕ} (ha : ∀ e, a e ≤ c)
    (r : (Face (k - 1) I → ℕ) → ℕ) {δ : ℝ} (hδ : 0 < δ) {t : ℕ}
    (ht : ∀ X, P.size X ≤ t) (L : ℕ)
    (hL : (c : ℝ) * Fintype.card (Face k I) < δ ^ 4 * (L : ℝ)) :
    ∃ Q : FacePartition k I V, Q.Refines P ∧
      (∀ X, Q.size X ≤ scheduledFaceRefinementBound k r t L) ∧
      (∀ e j, Q.irregularMass e Finset.univ
        (fun p => RegularOn (labelCell (label e) j) (Q.cell e p) (FaceTest (r Q.size) e)
          (relativeDensity (labelCell (label e) j) (Q.cell e p)) δ) <
        δ * (Fintype.card (LocalVertices V e.val) : ℝ)) ∧
      ∀ e, (∑ j : Fin (a e), Q.irregularMass e Finset.univ
        (fun p => RegularOn (labelCell (label e) j) (Q.cell e p) (FaceTest (r Q.size) e)
          (relativeDensity (labelCell (label e) j) (Q.cell e p)) δ)) ≤
        (c : ℝ) * δ * (Fintype.card (LocalVertices V e.val) : ℝ) := by
  obtain ⟨Q, hQP, hsize, hgood, _⟩ :=
    P.exists_bounded_cell_family_regularity a label ha r hδ ht L hL
  have hcounts : ∀ e j, Q.irregularMass e Finset.univ
      (fun p => RegularOn (labelCell (label e) j) (Q.cell e p) (FaceTest (r Q.size) e)
        (relativeDensity (labelCell (label e) j) (Q.cell e p)) δ) <
      δ * (Fintype.card (LocalVertices V e.val) : ℝ) := by
    intro e j
    exact (Q.badMass_lt_iff_irregularMass_lt e (labelCell (label e) j) (r Q.size) δ).mp
      (hgood e j)
  refine ⟨Q, hQP, hsize, hcounts, fun e => ?_⟩
  calc
    _ ≤ ∑ _j : Fin (a e), δ * (Fintype.card (LocalVertices V e.val) : ℝ) :=
      Finset.sum_le_sum (fun j _ => (hcounts e j).le)
    _ = (a e : ℝ) * (δ * Fintype.card (LocalVertices V e.val)) := by simp
    _ ≤ (c : ℝ) * δ * Fintype.card (LocalVertices V e.val) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast ha e)
        (mul_nonneg hδ.le (Nat.cast_nonneg _))

end Bounded

/-- The common complexity bound precedes the clusters and the actual
upper-cell label maps. It also preserves any bounded initial lower partition. -/
theorem exists_cell_family_regularity_bound (k : ℕ) (I : Type u)
    [Fintype I] [LinearOrder I] (c t₀ : ℕ)
    (r : (Face (k - 1) I → ℕ) → ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t : ℕ, t₀ ≤ t ∧
      ∀ (V : I → Type v) [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
        (P : FacePartition k I V), (∀ X, P.size X ≤ t₀) →
        ∀ (a : Face k I → ℕ), (∀ e, a e ≤ c) →
        ∀ (label : ∀ e : Face k I, LocalVertices V e.val → Fin (a e)),
        ∃ Q : FacePartition k I V, Q.Refines P ∧
          (∀ X, Q.size X ≤ t) ∧
          (∀ e j, Q.badMass e (labelCell (label e) j) (r Q.size) δ < δ) ∧
          ∀ e, (∑ j : Fin (a e), Q.badMass e (labelCell (label e) j) (r Q.size) δ) ≤
            (c : ℝ) * δ := by
  obtain ⟨L, hL⟩ := exists_nat_gt
    (((c : ℝ) * Fintype.card (Face k I)) / δ ^ 4)
  have hL' : (c : ℝ) * Fintype.card (Face k I) < δ ^ 4 * (L : ℝ) := by
    have h := (div_lt_iff₀ (pow_pos hδ 4)).mp hL
    simpa only [mul_comm] using h
  refine ⟨scheduledFaceRefinementBound k r t₀ L,
    le_scheduledFaceRefinementBound k r t₀ L, ?_⟩
  intro V _ _ P hP a ha label
  exact P.exists_bounded_cell_family_regularity a label ha r hδ hP L hL'

end SingletonTransfer.Regularity.FacePartition
