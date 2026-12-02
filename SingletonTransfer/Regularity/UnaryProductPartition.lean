module

public import SingletonTransfer.Regularity.UniformCells
public import SingletonTransfer.Regularity.EnergyPartition
public import Mathlib.Data.Fintype.BigOperators

/-!
# One vertex partition and its actual product cells

A single partition is shared by every coordinate of every relation. A
family of rectangular witnesses is recorded by actual unary membership
bits. The resulting partition therefore refines the old partition and
makes every witness measurable without introducing higher-face labels.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

open scoped BigOperators
open WeightedKernel Reduced.Sampling

universe u v w

attribute [local instance] Classical.propDecidable

/-- A finite unary partition, allowing unused labels. -/
structure UnaryPartition (X : Type u) where
  size : ℕ
  label : X → Fin size

namespace UnaryPartition

variable {X : Type u} {J : Type v} {B : Type w}

/-- Equal fine labels imply equal coarse labels. -/
def Refines (Q P : UnaryPartition X) : Prop := P.label.FactorsThrough Q.label

theorem Refines.refl (P : UnaryPartition X) : P.Refines P := fun _ _ h => h

theorem Refines.trans {P Q R : UnaryPartition X}
    (hRQ : R.Refines Q) (hQP : Q.Refines P) : R.Refines P :=
  fun _ _ h => hQP (hRQ h)

/-- The coordinatewise label of an actual tuple. -/
def profile (P : UnaryPartition X) (J : Type v) : (J → X) → (J → Fin P.size) :=
  fun x i => P.label (x i)

theorem Refines.profile_factors {P Q : UnaryPartition X}
    (hQP : Q.Refines P) (J : Type v) :
    (P.profile J).FactorsThrough (Q.profile J) := by
  intro x y h
  exact funext fun i => hQP (congrFun h i)

variable [Fintype J] [DecidableEq J]

/-- Every coordinate set is arbitrary; all tests are actual products. -/
def RectangleTest (W : Finset (J → X)) : Prop :=
  ∃ Z : J → Finset X, Fintype.piFinset Z = W

variable [Fintype B]

/-- Record all unary sides of every rectangular witness. -/
def refineWitnessFamily (P : UnaryPartition X) (S : B → J → Finset X) :
    UnaryPartition X where
  size := Fintype.card (Fin P.size × (B × J → Bool))
  label x := (Fintype.equivFin (Fin P.size × (B × J → Bool)))
    (P.label x, fun b => decide (x ∈ S b.1 b.2))

theorem refineWitnessFamily_size (P : UnaryPartition X) (S : B → J → Finset X) :
    (P.refineWitnessFamily S).size = P.size * 2 ^ (Fintype.card B * Fintype.card J) := by
  simp only [refineWitnessFamily, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fun, Fintype.card_bool]

theorem refineWitnessFamily_refines (P : UnaryPartition X) (S : B → J → Finset X) :
    (P.refineWitnessFamily S).Refines P := by
  intro x y h
  exact congrArg Prod.fst ((Fintype.equivFin _).injective h)

/-- One membership bit is read from the actual refined vertex label. -/
theorem witnessMembership_factors (P : UnaryPartition X)
    (S : B → J → Finset X) (b : B) (i : J) {x y : X}
    (h : (P.refineWitnessFamily S).label x = (P.refineWitnessFamily S).label y) :
    x ∈ S b i ↔ y ∈ S b i := by
  have he := congrArg Prod.snd ((Fintype.equivFin _).injective h)
  exact decide_eq_decide.mp (congrFun he (b, i))

/-- Every selected rectangle is constant on the refined product cells. -/
theorem witness_indicator_factors_profile (P : UnaryPartition X)
    (S : B → J → Finset X) (b : B) :
    (indicator (Fintype.piFinset (S b))).FactorsThrough
      ((P.refineWitnessFamily S).profile J) := by
  intro x y h
  have hm : x ∈ Fintype.piFinset (S b) ↔ y ∈ Fintype.piFinset (S b) := by
    simp only [Fintype.mem_piFinset]
    exact forall_congr' fun i => P.witnessMembership_factors S b i (congrFun h i)
  by_cases hx : x ∈ Fintype.piFinset (S b)
  · simp only [indicator, hx, hm.mp hx, ite_true]
  · have hy : y ∉ Fintype.piFinset (S b) := fun hy => hx (hm.mpr hy)
    simp only [indicator, hx, hy, ite_false]

variable [Fintype X]

/-- Restricting a measurable rectangle to an old cell remains measurable. -/
theorem witness_inter_cell_indicator_factors_profile (P : UnaryPartition X)
    (S : B → J → Finset X) (b : B) (a : J → Fin P.size) :
    (indicator (Fintype.piFinset (S b) ∩ labelCell (P.profile J) a)).FactorsThrough
      ((P.refineWitnessFamily S).profile J) := by
  intro x y h
  have hm : x ∈ Fintype.piFinset (S b) ↔ y ∈ Fintype.piFinset (S b) := by
    simp only [Fintype.mem_piFinset]
    exact forall_congr' fun i => P.witnessMembership_factors S b i (congrFun h i)
  have hp := (P.refineWitnessFamily_refines S).profile_factors J h
  simp only [indicator, Finset.mem_inter, mem_labelCell, hm, hp]

end UnaryPartition
end SingletonTransfer.Regularity
