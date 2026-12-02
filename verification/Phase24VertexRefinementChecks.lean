module

public import SingletonTransfer.Regularity.ParentCollisionMass

/-! Kernel checks for genuine sibling classes and actual parent-collision mass. -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.Phase24VertexRefinementChecks

open scoped BigOperators
open LocalVertices PartiteComplex VertexRefinement

local instance : DecidableEq Unit := Classical.decEq _
local instance : DecidableEq (Fin 0) := Classical.decEq _
local instance : DecidableEq (Fin 1) := Classical.decEq _
local instance : DecidableEq (Fin 2) := Classical.decEq _
local instance : DecidableEq (Fin 3) := Classical.decEq _
local instance : DecidableEq (Fin 5) := Classical.decEq _

private def siblingParent : Fin 2 → Unit := fun _ => ()

private def siblingEmbedding (j : Fin 2) : Unit ↪ Fin 2 where
  toFun := fun _ => j
  inj' := fun _ _ _ => Subsingleton.elim _ _

private theorem siblingMap_injective :
    Function.Injective (vertexMap (V := fun _ : Unit => Fin 2) siblingParent siblingEmbedding) := by
  rintro ⟨i, x⟩ ⟨j, y⟩ h
  have hij : i = j := congrArg (fun z : Sigma (fun _ : Unit => Fin 2) => z.2) h
  subst j
  have hxy : x = y := Subsingleton.elim _ _
  cases hxy
  rfl

private def siblingFace : Finset (Fin 2) := Finset.univ

private theorem siblingFace_not_crossing : ¬ ParentCrossing siblingParent siblingFace := by
  intro h
  have he : (0 : Fin 2) = 1 := h (by simp [siblingFace]) (by simp [siblingFace]) rfl
  have hv := congrArg Fin.val he
  norm_num at hv

private def oldFull (X : Finset Unit) :
    Finset (LocalVertices (fun _ : Unit => Fin 2) X) := Finset.univ

private def siblingFull (X : Finset (Fin 2)) :
    Finset (LocalVertices (fun _ : Fin 2 => Unit) X) := Finset.univ

/-- Each five-vertex parent really produces two disjoint two-vertex children
and one discarded vertex, even though no divisible-size premise is supplied. -/
example : ∃ P : ∀ _ : Fin 2,
      InitialVertexPartition ∅ (fun _ : Fin 5 => (0 : Fin 1)) 2,
    (∀ i, (P i).count = 2 ∧ (P i).exceptional.card = 1) ∧
      Function.Injective (vertexMap (V := fun _ : Fin 2 => Fin 5)
        (ParentBlocks.parent P) (ParentBlocks.coordinateEmbedding P)) := by
  let P := ParentBlocks.partitions (fun _ : Fin 2 => fun _ : Fin 5 => (0 : Fin 1)) 2 (by decide)
  refine ⟨P, ?_, ParentBlocks.vertexMap_injective P⟩
  intro i
  have htotal := (P i).count_mul_size_add_exceptional
  have herr := (P i).exceptional_bound
  norm_num at htotal herr
  omega

/-- Sibling classes share a parent while their actual vertices remain distinct.
The parent collision event detects this injective tuple. -/
example : Function.Injective (vertexMap (V := fun _ : Unit => Fin 2) siblingParent siblingEmbedding) ∧
    Function.Injective (fun i : Fin 2 => (⟨i, ()⟩ : Sigma (fun _ : Fin 2 => Unit))) ∧
    (fun i : Fin 2 => (⟨i, ()⟩ : Sigma (fun _ : Fin 2 => Unit))) ∈
      parentCollisionTuples siblingParent 2 := by
  refine ⟨siblingMap_injective, ?_, ?_⟩
  · intro i j hij
    exact congrArg Sigma.fst hij
  · rw [mem_parentCollisionTuples]
    intro h
    have he : (0 : Fin 2) = 1 := h rfl
    have hv := congrArg Fin.val he
    norm_num at hv

/-- The independent completion retains the real sibling assignment. The old
type-only image construction would force equal vertices and delete it. -/
example : completedParentRelations siblingParent siblingEmbedding oldFull siblingFull siblingFace =
      Finset.univ ∧
    vertexPullbackRelations siblingEmbedding (pullbackRelations siblingParent oldFull) siblingFace = ∅ := by
  constructor
  · exact completedParentRelations_of_not_crossing _ _ _ _ _ siblingFace_not_crossing
  · apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    rw [mem_vertexPullbackRelations] at hx
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hx
    have hzero := congrFun ha (⟨0, by simp [siblingFace]⟩ : siblingFace)
    have hone := congrFun ha (⟨1, by simp [siblingFace]⟩ : siblingFace)
    have he : (0 : Fin 2) = 1 := hzero.symm.trans hone
    have hv := congrArg Fin.val he
    norm_num at hv

private def threeParent (j : Fin 3) : Fin 2 := if j = 2 then 1 else 0

private def zeroEmbedding (_ : Fin 3) : Fin 1 ↪ Fin 2 where
  toFun := fun _ => 0
  inj' := fun _ _ _ => Subsingleton.elim _ _

private def crossingFace : Finset (Fin 3) := {0, 2}

private theorem crossingFace_crossing : ParentCrossing threeParent crossingFace := by
  have h02 : (0 : Fin 3) ≠ 2 := by
    intro h
    have hv := congrArg Fin.val h
    omega
  have h01 : (0 : Fin 2) ≠ 1 := by
    intro h
    have hv := congrArg Fin.val h
    omega
  have hzero : threeParent 0 = 0 := ite_eq_right h02
  have htwo : threeParent 2 = 1 := ite_eq_left rfl
  intro i hi j hj hij
  have hi' : i = 0 ∨ i = 2 := by
    change i ∈ insert 0 ({2} : Finset (Fin 3)) at hi
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hi
  have hj' : j = 0 ∨ j = 2 := by
    change j ∈ insert 0 ({2} : Finset (Fin 3)) at hj
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hj
  rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl
  · rfl
  · exact (h01 (hzero.symm.trans (hij.trans htwo))).elim
  · exact (h01 (hzero.symm.trans (hij.symm.trans htwo))).elim
  · rfl

/-- On an actual crossing pair, old relations intersect the one-point box
exactly; arbitrary changes on all colliding faces leave its lower domain intact. -/
example (R : ∀ X : Finset (Fin 2), Finset (LocalVertices (fun _ : Fin 2 => Fin 2) X))
    (S T : ∀ X : Finset (Fin 3), Finset (LocalVertices (fun _ : Fin 3 => Fin 1) X)) :
    (completedParentRelations threeParent zeroEmbedding R S crossingFace).image
      (assignmentEmbedding threeParent zeroEmbedding crossingFace crossingFace_crossing) =
        R (crossingFace.image threeParent) ∩
          assignmentBox threeParent zeroEmbedding crossingFace crossingFace_crossing ∧
    lowerDomain (completedParentRelations threeParent zeroEmbedding R S) crossingFace =
      lowerDomain (completedParentRelations threeParent zeroEmbedding R T) crossingFace ∧
    (assignmentBox (V := fun _ : Fin 2 => Fin 2)
      threeParent zeroEmbedding crossingFace crossingFace_crossing).card = 1 := by
  refine ⟨image_completedParentRelations _ _ _ _ _ crossingFace_crossing, ?_, ?_⟩
  · rw [lowerDomain_completedParentRelations _ _ _ _ _ crossingFace_crossing,
      lowerDomain_completedParentRelations _ _ _ _ _ crossingFace_crossing]
  · rw [card_assignmentBox]
    simp [LocalVertices]

/-- The volume sum vanishes for empty actual classes and for rank one. The
nonempty sibling example satisfies the callable factorial-volume budget. -/
example : parentCollisionAssignmentMass (W := fun _ : Fin 2 => Fin 0) siblingParent 3 = 0 ∧
    parentCollisionAssignmentMass (W := fun _ : Fin 2 => Unit) siblingParent 1 = 0 ∧
    (2 : ℝ) * parentCollisionAssignmentMass (W := fun _ : Fin 2 => Unit) siblingParent 2 ≤ 4 := by
  refine ⟨parentCollisionAssignmentMass_eq_zero_of_card_eq_zero _ _ (by simp),
    parentCollisionAssignmentMass_eq_zero_of_rank_le_one _ _ (by decide), ?_⟩
  have h := parentCollisionAssignmentMass_le_of_vertexEmbedding (V := fun _ : Unit => Fin 2)
    siblingParent siblingEmbedding
    siblingMap_injective 2 (M := 2) (by norm_num) (fun _ => by norm_num)
  norm_num at h ⊢
  exact h

end SingletonTransfer.Regularity.Phase24VertexRefinementChecks
