module

public import SingletonTransfer.Regularity.RegularizeLabels
public import SingletonTransfer.Regularity.CellFamilyRegularity

/-!
# Actual layer-to-layer regular approximation

One bounded refinement of shared lower faces controls every upper colour.
Recolouring all its exceptional polyads makes every resulting upper colour
regular on every fine polyad. The number of changed actual assignments is
at most `c * δ * N` on each constituent. Densities are the resulting actual
densities; neither equitability nor prescribed target densities is asserted.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.FacePartition

open scoped BigOperators

universe u v

attribute [local instance] Classical.propDecidable

section FixedHost

variable {k : ℕ} {I : Type u} [LinearOrder I]
  {V : I → Type v} [∀ i, Fintype (V i)] {a : Face k I → ℕ}

/-- Actual upper-label repair relative to one lower-face partition. -/
def repairCellLabels (P : FacePartition k I V)
    (label : ∀ e : Face k I, LocalVertices V e.val → Fin (a e))
    (c₀ : ∀ e, Fin (a e)) (q : ℕ) (δ : ℝ) (e : Face k I) :
    LocalVertices V e.val → Fin (a e) :=
  RegularLabels.repair (P.profile e) (label e) (c₀ e) (FaceTest q e) δ

/-- Every repaired upper colour is regular on every fine polyad. -/
theorem regularOn_repairCellLabels (P : FacePartition k I V)
    (label : ∀ e : Face k I, LocalVertices V e.val → Fin (a e))
    (c₀ : ∀ e, Fin (a e)) (q : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (e : Face k I) (j : Fin (a e)) (p : P.Profile e) :
    RegularOn (labelCell (P.repairCellLabels label c₀ q δ e) j) (P.cell e p)
      (FaceTest q e)
      (relativeDensity (labelCell (P.repairCellLabels label c₀ q δ e) j) (P.cell e p)) δ := by
  have hD : (fun x y : LocalVertices V e.val => Fintype.decidablePiFintype x y) =
      (fun x y => Classical.propDecidable (x = y)) := Subsingleton.elim _ _
  rw [hD]
  simpa only [repairCellLabels, P.labelCell_profile] using
    RegularLabels.regularOn_repair (P.profile e) (label e) (c₀ e)
      (FaceTest q e) hδ p j

/-- The generic exceptional assignment count is the actual polyad mass. -/
theorem cast_card_badAssignments_eq_irregularMass (P : FacePartition k I V)
    (label : ∀ e : Face k I, LocalVertices V e.val → Fin (a e))
    (q : ℕ) (δ : ℝ) (e : Face k I) (j : Fin (a e)) :
    ((RegularLabels.badAssignments (P.profile e) (label e) (FaceTest q e) δ j).card : ℝ) =
      P.irregularMass e Finset.univ
        (fun p => RegularOn (labelCell (label e) j) (P.cell e p) (FaceTest q e)
          (relativeDensity (labelCell (label e) j) (P.cell e p)) δ) := by
  have hD : (fun x y : LocalVertices V e.val => Fintype.decidablePiFintype x y) =
      (fun x y => Classical.propDecidable (x = y)) := Subsingleton.elim _ _
  rw [hD]
  rw [P.irregularMass_eq_card]
  simp only [RegularLabels.badAssignments, P.labelCell_profile]

/-- Recolouring cost is bounded by the sum of the actual upper-cell bad masses. -/
theorem repairCellLabels_change_le (P : FacePartition k I V)
    (label : ∀ e : Face k I, LocalVertices V e.val → Fin (a e))
    (c₀ : ∀ e, Fin (a e)) (q : ℕ) (δ : ℝ) (e : Face k I) :
    ((Finset.univ.filter fun x => P.repairCellLabels label c₀ q δ e x ≠ label e x).card : ℝ) ≤
      ∑ j : Fin (a e), P.irregularMass e Finset.univ
        (fun p => RegularOn (labelCell (label e) j) (P.cell e p) (FaceTest q e)
          (relativeDensity (labelCell (label e) j) (P.cell e p)) δ) := by
  have hchanged : (Finset.univ.filter fun x =>
      P.repairCellLabels label c₀ q δ e x ≠ label e x) =
      RegularLabels.changedAssignments (P.profile e) (label e) (c₀ e) (FaceTest q e) δ := by
    ext x
    simp only [RegularLabels.changedAssignments, repairCellLabels,
      Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hx => (Finset.mem_filter.mp hx).2,
      fun hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
  rw [hchanged]
  refine (RegularLabels.cast_card_changedAssignments_le
    (P.profile e) (label e) (c₀ e) (FaceTest q e) δ).trans_eq ?_
  apply Finset.sum_congr rfl
  intro j _
  exact P.cast_card_badAssignments_eq_irregularMass label q δ e j

variable [Fintype I] [∀ i, Nonempty (V i)]

/-- A bounded actual lower refinement and a small upper recolouring make
every upper colour regular on every fine polyad. -/
theorem exists_bounded_cell_regularization (P : FacePartition k I V)
    (a : Face k I → ℕ)
    (label : ∀ e : Face k I, LocalVertices V e.val → Fin (a e))
    (c₀ : ∀ e, Fin (a e)) {c : ℕ} (ha : ∀ e, a e ≤ c)
    (r : (Face (k - 1) I → ℕ) → ℕ) {δ : ℝ} (hδ : 0 < δ) {t : ℕ}
    (ht : ∀ X, P.size X ≤ t) (L : ℕ)
    (hL : (c : ℝ) * Fintype.card (Face k I) < δ ^ 4 * (L : ℝ)) :
    ∃ Q : FacePartition k I V,
      ∃ label' : ∀ e : Face k I, LocalVertices V e.val → Fin (a e),
        Q.Refines P ∧
        (∀ X, Q.size X ≤ scheduledFaceRefinementBound k r t L) ∧
        (∀ e j p, RegularOn (labelCell (label' e) j) (Q.cell e p) (FaceTest (r Q.size) e)
          (relativeDensity (labelCell (label' e) j) (Q.cell e p)) δ) ∧
        ∀ e, ((Finset.univ.filter fun x => label' e x ≠ label e x).card : ℝ) ≤
          (c : ℝ) * δ * Fintype.card (LocalVertices V e.val) := by
  obtain ⟨Q, hQP, hsize, _hgood, hmass⟩ :=
    P.exists_bounded_cell_family_regularity_counts a label ha r hδ ht L hL
  refine ⟨Q, Q.repairCellLabels label c₀ (r Q.size) δ, hQP, hsize,
    fun e j p => Q.regularOn_repairCellLabels label c₀ (r Q.size) hδ e j p, ?_⟩
  intro e
  exact (Q.repairCellLabels_change_le label c₀ (r Q.size) δ e).trans (hmass e)

end FixedHost

/-- The regular-approximation complexity bound precedes the clusters,
the prescribed initial lower partition and all actual upper label maps. -/
theorem exists_cell_regularization_bound (k : ℕ) (I : Type u) [Fintype I] [LinearOrder I]
    (c t₀ : ℕ) (r : (Face (k - 1) I → ℕ) → ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t : ℕ, t₀ ≤ t ∧
      ∀ (V : I → Type v) [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
        (P : FacePartition k I V), (∀ X, P.size X ≤ t₀) →
        ∀ (a : Face k I → ℕ), (∀ e, a e ≤ c) →
        ∀ (label : ∀ e : Face k I, LocalVertices V e.val → Fin (a e))
          (_c₀ : ∀ e, Fin (a e)),
        ∃ Q : FacePartition k I V,
          ∃ label' : ∀ e : Face k I, LocalVertices V e.val → Fin (a e),
            Q.Refines P ∧ (∀ X, Q.size X ≤ t) ∧
            (∀ e j p, RegularOn (labelCell (label' e) j) (Q.cell e p) (FaceTest (r Q.size) e)
              (relativeDensity (labelCell (label' e) j) (Q.cell e p)) δ) ∧
            ∀ e, ((Finset.univ.filter fun x => label' e x ≠ label e x).card : ℝ) ≤
              (c : ℝ) * δ * Fintype.card (LocalVertices V e.val) := by
  obtain ⟨L, hL⟩ := exists_nat_gt (((c : ℝ) * Fintype.card (Face k I)) / δ ^ 4)
  have hL' : (c : ℝ) * Fintype.card (Face k I) < δ ^ 4 * (L : ℝ) := by
    have h := (div_lt_iff₀ (pow_pos hδ 4)).mp hL
    simpa only [mul_comm] using h
  refine ⟨scheduledFaceRefinementBound k r t₀ L,
    le_scheduledFaceRefinementBound k r t₀ L, ?_⟩
  intro V _ _ P hP a ha label c₀
  exact P.exists_bounded_cell_regularization a label c₀ ha r hδ hP L hL'

end SingletonTransfer.Regularity.FacePartition
