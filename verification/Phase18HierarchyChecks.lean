module

public import SingletonTransfer.Regularity.ComplexCommonRefinement

/-!
Kernel examples for actual hierarchy refinement: unused labels, exact
aggregation, incompatible common-refinement profiles, restricted cells,
and empty alphabets with empty clusters.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open SingletonTransfer SingletonTransfer.Regularity
open SingletonTransfer.Regularity.ComplexPartition
open SingletonTransfer.Regularity.PartiteComplex

namespace Phase18HierarchyChecks

attribute [local instance] Classical.propDecidable

local instance : DecidableEq (Fin 1) := fun x y => Classical.propDecidable (x = y)
local instance : DecidableEq (Fin 2) := fun x y => Classical.propDecidable (x = y)

def whole : ↥(completeFaces (I := Fin 1) 1) := ⟨Finset.univ, by simp⟩

theorem zero_mem (X : ↥(completeFaces (I := Fin 1) 1)) : (0 : Fin 1) ∈ X.val := by
  have hX := ((mem_completeFaces 1 X.val).mp X.property).1
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < X.val.card)
  simpa only [Subsingleton.elim i 0] using hi

def labels : Labeling (fun _ : Fin 1 => Fin 2) 1 (fun _ => 2) where
  label X x := x ⟨0, zero_mem X⟩

def coarse : Labeling (fun _ : Fin 1 => Fin 2) 1 (fun _ => 2) where
  label _ _ := 0

def p0 : Profile (Fin 1) 1 (fun _ => 2) := fun _ => 0
def p1 : Profile (Fin 1) 1 (fun _ => 2) := fun _ => 1

theorem refines : labels.Refines coarse := fun _ _ _ _ => rfl

theorem coarse_zero : fiber coarse p0 = Finset.univ := by
  ext x
  simp only [mem_fiber, Finset.mem_univ, iff_true]
  rfl

theorem coarse_one : fiber coarse p1 = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have h := congrArg Fin.val (congrFun ((mem_fiber coarse p1 x).mp hx) whole)
  norm_num [coarse, p1, ofAssignment] at h

-- 1. All actual mass aggregates over the used old label, including unequal label use.
example : (∑ q ∈ refines.profilesAbove p0, (fiber labels q.val).card) = 2 := by
  rw [refines.sum_card_fiber_eq, coarse_zero, Finset.card_univ]
  simp [Fintype.card_pi]

-- 2. An unused old label has no realized new profiles above it.
example : refines.profilesAbove p1 = ∅ := by
  apply Finset.not_nonempty_iff_eq_empty.mp
  rw [refines.profilesAbove_nonempty_iff, coarse_one]
  simp

-- 3. Pairing labels with themselves yields four formal profiles but an empty mixed fiber.
example : Fintype.card (Profile (Fin 1) 1 (fun _ => 2 * 2)) = 4 ∧
    fiber (labels.product labels) (profileProdEquiv _ _ (p0, p1)) = ∅ := by
  constructor
  · rw [card_profile]
    norm_num
  · rw [fiber_product_eq_inter]
    apply Finset.disjoint_iff_inter_eq_empty.mp
    apply fibers_disjoint
    intro h
    have hv := congrArg Fin.val (congrFun h whole)
    norm_num [p0, p1] at hv

-- 4. The common refinement preserves both initial structures, also after restriction.
example : ((labels.product coarse).restrict ({0} : Finset (Fin 1))).Refines
      (labels.restrict {0}) ∧
    ((labels.product coarse).restrict ({0} : Finset (Fin 1))).Refines
      (coarse.restrict {0}) := by
  exact ⟨(labels.product_refines_left coarse).restrict {0},
    (labels.product_refines_right coarse).restrict {0}⟩

-- 5. Actual exceptional assignments are aggregated exactly, not by label counts.
example : (∑ q ∈ refines.profilesAbove p0,
    (({fun _ : Fin 1 => (1 : Fin 2)} : Finset (Fin 1 → Fin 2)) ∩ fiber labels q.val).card)
      = 1 := by
  rw [refines.sum_card_inter_fiber_eq, coarse_zero]
  simp

def emptyLabels : Labeling (fun _ : Fin 1 => Fin 0) 1 (fun _ => 0) where
  label X x := Fin.elim0 (x ⟨0, zero_mem X⟩)

def paddedEmpty : Labeling (fun _ : Fin 1 => Fin 0) 1 (fun _ => 2) where
  label _ _ := 0

-- 6. Empty alphabets and empty clusters still admit a common refinement.
example : (emptyLabels.product paddedEmpty).Refines emptyLabels ∧
    (emptyLabels.product paddedEmpty).Refines paddedEmpty ∧
    Fintype.card (Profile (Fin 1) 1 (fun _ => 0 * 2)) = 0 := by
  refine ⟨emptyLabels.product_refines_left paddedEmpty,
    emptyLabels.product_refines_right paddedEmpty, ?_⟩
  rw [card_profile]
  norm_num

end Phase18HierarchyChecks
