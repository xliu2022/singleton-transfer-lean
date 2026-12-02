module

public import SingletonTransfer.Regularity.ComplexProfileRestriction
public import Mathlib.Data.Set.Function

/-!
# Refinement of actual multilayer labels

A refinement remembers every old face label. The definition only compares
labels attained by actual local assignments, so unused or empty alphabets
require no artificial projection. On realized complete profiles the old
profile is uniquely determined, and all actual cells and boundaries refine.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open PartiteComplex

universe u v

attribute [local instance] Classical.propDecidable

variable {I : Type u} [Fintype I] {V : I → Type v}
  {s : ℕ} {a b c : ℕ → ℕ}

/-- Equal new face labels imply equal old face labels. -/
def Labeling.Refines (Q : Labeling V s b) (P : Labeling V s a) : Prop :=
  ∀ X, (P.label X).FactorsThrough (Q.label X)

theorem Labeling.Refines.refl (P : Labeling V s a) : P.Refines P :=
  fun _ _ _ h => h

theorem Labeling.Refines.trans {P : Labeling V s a} {Q : Labeling V s b}
    {R : Labeling V s c} (hRQ : R.Refines Q) (hQP : Q.Refines P) :
    R.Refines P := fun X _ _ h => hQP X (hRQ X h)

/-- Face refinement determines the old complete profile of each assignment. -/
theorem Labeling.Refines.profile_factors {P : Labeling V s a}
    {Q : Labeling V s b} (hQP : Q.Refines P) :
    (ofAssignment P).FactorsThrough (ofAssignment Q) := by
  intro x y h
  funext X
  exact hQP X (congrFun h X)

/-- Refinement persists on every actual subset of the index set. -/
theorem Labeling.Refines.restrict {P : Labeling V s a}
    {Q : Labeling V s b} (hQP : Q.Refines P) (X : Finset I) :
    (Q.restrict X).Refines (P.restrict X) := by
  intro Y x y h
  apply congrArg (Fin.cast (congrArg a (card_liftFace X Y)))
  exact hQP (liftFace X Y)
    (Fin.cast_injective (congrArg b (card_liftFace X Y)) h)

/-- The unique old profile induced by a realized new complete profile. -/
def Labeling.Refines.coarseProfile {P : Labeling V s a} {Q : Labeling V s b}
    (_hQP : Q.Refines P) (q : Set.range (ofAssignment Q)) : Profile I s a :=
  ofAssignment P (Classical.choose q.property)

/-- The old profile does not depend on the chosen realization. -/
theorem Labeling.Refines.coarseProfile_eq {P : Labeling V s a}
    {Q : Labeling V s b} (hQP : Q.Refines P)
    (q : Set.range (ofAssignment Q)) {x : ∀ i, V i}
    (hx : ofAssignment Q x = q.val) :
    hQP.coarseProfile q = ofAssignment P x := by
  apply hQP.profile_factors
  exact (Classical.choose_spec q.property).trans hx.symm

@[simp] theorem Labeling.Refines.coarseProfile_ofAssignment
    {P : Labeling V s a} {Q : Labeling V s b} (hQP : Q.Refines P)
    (x : ∀ i, V i) :
    hQP.coarseProfile ⟨ofAssignment Q x, ⟨x, rfl⟩⟩ = ofAssignment P x :=
  hQP.coarseProfile_eq _ rfl

/-- Every actual local assignment with a specified new label has its
prescribed old label. Realizability supplies the comparison assignment. -/
theorem Labeling.Refines.label_eq_coarseProfile {P : Labeling V s a}
    {Q : Labeling V s b} (hQP : Q.Refines P)
    (q : Set.range (ofAssignment Q)) (X : ↥(completeFaces (I := I) s))
    {x : LocalVertices V X.val} (hx : Q.label X x = q.val X) :
    P.label X x = hQP.coarseProfile q X := by
  apply hQP X
  exact hx.trans (congrFun (Classical.choose_spec q.property) X).symm

variable [∀ i, Fintype (V i)]

/-- A realized new profile lies entirely inside its unique old profile. -/
theorem Labeling.Refines.fiber_subset {P : Labeling V s a}
    {Q : Labeling V s b} (hQP : Q.Refines P)
    (q : Set.range (ofAssignment Q)) :
    fiber Q q.val ⊆ fiber P (hQP.coarseProfile q) := by
  intro x hx
  exact (mem_fiber P _ x).mpr
    (hQP.coarseProfile_eq q ((mem_fiber Q _ x).mp hx)).symm

/-- Every coherent new local cell refines its old cell. -/
theorem Labeling.Refines.relation_subset {P : Labeling V s a}
    {Q : Labeling V s b} (hQP : Q.Refines P)
    (q : Set.range (ofAssignment Q)) (X : Finset I) :
    relation Q q.val X ⊆ relation P (hQP.coarseProfile q) X := by
  intro x hx
  apply (mem_relation P _ X x).mpr
  intro Y hYX
  exact hQP.label_eq_coarseProfile q Y ((mem_relation Q _ X x).mp hx Y hYX)

/-- The same containment holds for the actual lower boundaries. -/
theorem Labeling.Refines.lowerDomain_subset {P : Labeling V s a}
    {Q : Labeling V s b} (hQP : Q.Refines P)
    (q : Set.range (ofAssignment Q)) (X : Finset I) :
    lowerDomain (relation Q q.val) X ⊆
      lowerDomain (relation P (hQP.coarseProfile q)) X := by
  intro x hx
  apply (mem_lowerDomain_relation_iff P _ X x).mpr
  intro Y hYX hcard
  exact hQP.label_eq_coarseProfile q Y
    ((mem_lowerDomain_relation_iff Q _ X x).mp hx Y hYX hcard)

/-- A nonempty fine fiber determines exactly one coarse fiber. -/
theorem Labeling.Refines.existsUnique_containing_fiber {P : Labeling V s a}
    {Q : Labeling V s b} (hQP : Q.Refines P)
    {q : Profile I s b} (hq : (fiber Q q).Nonempty) :
    ∃! p : Profile I s a, fiber Q q ⊆ fiber P p := by
  obtain ⟨x, hx⟩ := hq
  let qr : Set.range (ofAssignment Q) := ⟨q, ⟨x, (mem_fiber Q q x).mp hx⟩⟩
  refine ⟨hQP.coarseProfile qr, hQP.fiber_subset qr, ?_⟩
  intro p hp
  have hxP := (mem_fiber P p x).mp (hp hx)
  exact hxP.symm.trans (hQP.coarseProfile_eq qr ((mem_fiber Q q x).mp hx)).symm

end SingletonTransfer.Regularity.ComplexPartition
