module

public import SingletonTransfer.Regularity.RankSourceSuccess
public import SingletonTransfer.Regularity.WeakRegularityEdits
public import SingletonTransfer.Regularity.DecodedBoundaryRegularity
public import SingletonTransfer.Regularity.EquitableProfileExtraction

/-!
# Original-source regularity from actual successful repair at every rank

The geometric stopping theorem supplies an actual repaired source with a
total face-edit budget. This file transfers regularity back to the original
source, at its own actual densities. All source colours share one heavy-edit
event. Neither the alphabet size nor the number of colours multiplies the
edit charge.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open scoped BigOperators
open PartiteComplex FacePartition

universe u v

attribute [local instance] Classical.propDecidable

variable {I : Type u} [Fintype I] [LinearOrder I] {V : I → Type v}
  [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] {a : ℕ → ℕ} {s k c q n : ℕ}

/-- Global boundary regularity makes the actual local all-colour
exceptional set empty. Every cell used here contains its defining point. -/
theorem irregularColourAssignments_eq_empty_of_rank_boundary_regular
    (P : Labeling V (k - 1) a)
    (g : ∀ e : Face k I, LocalVertices V e.val → Fin c) {γ : ℝ}
    (hreg : ∀ e p, (relation P p e.val).Nonempty → ∀ j,
      RegularOn ((relation P p e.val).filter (fun x => g e x = j))
        (relation P p e.val) (FaceTest q e)
        (relativeDensity ((relation P p e.val).filter (fun x => g e x = j))
          (relation P p e.val)) γ)
    (e : Face k I) :
    irregularColourAssignments (ofAssignment (P.restrict e.val)) (g e)
      (FaceTest q e) γ = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hx
  let p := ofAssignment (P.restrict e.val) x
  have hp : (fiber (P.restrict e.val) p).Nonempty :=
    ⟨x, (mem_fiber _ _ _).mpr rfl⟩
  obtain ⟨y, hy⟩ := exists_global_profile_of_local_fiber_nonempty P e.val p hp
  have hcell : labelCell (ofAssignment (P.restrict e.val)) p =
      relation P (ofAssignment P y) e.val := by
    rw [← hy, local_labelCell_eq_fiber, fiber_restrict_eq_relation]
  have hnonempty : (relation P (ofAssignment P y) e.val).Nonempty := by
    rw [← hcell, local_labelCell_eq_fiber]
    exact hp
  have h := (regularOn_filter_colour_iff (g e) j
    (relation P (ofAssignment P y) e.val) (FaceTest q e) γ).mp
      (hreg e (ofAssignment P y) hnonempty j)
  apply (mem_irregularAssignments _ _ _ _ x).mp hj
  simpa only [← hcell] using h

/-- The original source's actual bad assignments are charged only to the
terminal source edits, summed over all faces and all colours at once. -/
theorem RankSourceSuccess.total_original_irregularColourAssignments_le
    (P : Labeling V (k - 1) a)
    (f : ∀ e : Face k I, LocalVertices V e.val → Fin c)
    {γ ν ε θ : ℝ} (hs : RankSourceSuccess P f q γ ν n)
    (hγε : γ ≤ ε) (hε : 0 < ε) (hθ : 0 < θ)
    (hbudget : γ + θ + θ / ε ≤ ε) :
    (∑ e : Face k I,
      ((irregularColourAssignments (ofAssignment (P.restrict e.val)) (f e)
        (FaceTest q e) ε).card : ℝ)) ≤
      (ν / θ) * Fintype.card (Face k I) * (n : ℝ) ^ k := by
  obtain ⟨g, hreg, hedit⟩ := hs
  have hface (e : Face k I) :
      ((irregularColourAssignments (ofAssignment (P.restrict e.val)) (f e)
        (FaceTest q e) ε).card : ℝ) ≤
          ((changedLabels (f e) (g e)).card : ℝ) / θ := by
    have h := card_irregularColourAssignments_edit_le
      (ofAssignment (P.restrict e.val)) (g e) (f e) (FaceTest q e)
      hγε hε hθ hbudget
    rw [irregularColourAssignments_eq_empty_of_rank_boundary_regular P g hreg e,
      Finset.card_empty, Nat.cast_zero, zero_add, changedLabels_comm (g e) (f e)] at h
    exact h
  calc
    _ ≤ ∑ e : Face k I, ((changedLabels (f e) (g e)).card : ℝ) / θ :=
      Finset.sum_le_sum fun e _ => hface e
    _ = (∑ e : Face k I, ((changedLabels (f e) (g e)).card : ℝ)) / θ :=
      (Finset.sum_div _ _ _).symm
    _ ≤ (ν * Fintype.card (Face k I) * (n : ℝ) ^ k) / θ :=
      div_le_div_of_nonneg_right hedit hθ.le
    _ = _ := by ring

/-- The explicit perturbation scale depends only on the requested top
regularity error. It is chosen before all final hierarchy alphabets. -/
theorem RankSourceSuccess.total_original_irregularColourAssignments_le_explicit
    (P : Labeling V (k - 1) a)
    (f : ∀ e : Face k I, LocalVertices V e.val → Fin c)
    {ν ε : ℝ} (hε : 0 < ε)
    (hs : RankSourceSuccess P f q (ε / 2) ν n) :
    (∑ e : Face k I,
      ((irregularColourAssignments (ofAssignment (P.restrict e.val)) (f e)
        (FaceTest q e) ε).card : ℝ)) ≤
      (ν / (ε ^ 2 / (2 * (ε + 1)))) * Fintype.card (Face k I) * (n : ℝ) ^ k := by
  have hθ : 0 < ε ^ 2 / (2 * (ε + 1)) := by positivity
  have hden : ε + 1 ≠ 0 := ne_of_gt (by linarith : 0 < ε + 1)
  have hbudget : ε / 2 + ε ^ 2 / (2 * (ε + 1)) +
      (ε ^ 2 / (2 * (ε + 1))) / ε = ε := by
    field_simp
    ring
  exact hs.total_original_irregularColourAssignments_le P f
    (by linarith) hε hθ hbudget.le

end SingletonTransfer.Regularity.ComplexPartition
