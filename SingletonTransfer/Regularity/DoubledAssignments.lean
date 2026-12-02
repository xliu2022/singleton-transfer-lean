module

public import SingletonTransfer.Regularity.DoubledComplex

/-!
# Assignment pairs sharing their selected coordinates

Assignments on doubled indices are pairs of original assignments that
agree on the shared face. The exact count is the sum of the intersection
sizes of all pairs of outside fibers, including equal outside choices.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.PartiteComplex

open scoped BigOperators
open LocalVertices

universe u v

attribute [local instance] Classical.propDecidable

variable {I : Type u} [DecidableEq I] [Fintype I] {V : I → Type v}

/-- The original assignment on the first full copy. -/
def doubledLeftAssignment (X : Finset I)
    (a : ∀ j : DoubleIndex X, V (doubledType X j)) : ∀ i, V i :=
  fun i => a (Sum.inl i)

/-- The assignment on the additional outside copy. -/
def doubledOutsideAssignment (X : Finset I)
    (a : ∀ j : DoubleIndex X, V (doubledType X j)) :
    LocalVertices V (Finset.univ \ X) :=
  fun i => a (Sum.inr ⟨i.val, (Finset.mem_sdiff.mp i.property).2⟩)

/-- The original assignment read on the second copy. -/
def doubledRightAssignment (X : Finset I)
    (a : ∀ j : DoubleIndex X, V (doubledType X j)) : ∀ i, V i :=
  joinGlobal X (globalRestrict (doubledLeftAssignment X a) X)
    (doubledOutsideAssignment X a)

/-- Join the first full copy to the additional outside choices. -/
def joinDoubled (X : Finset I) (a : ∀ i, V i)
    (b : LocalVertices V (Finset.univ \ X)) :
    ∀ j : DoubleIndex X, V (doubledType X j)
  | Sum.inl i => a i
  | Sum.inr i => b ⟨i.val, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, i.property⟩⟩

@[simp] theorem doubledLeftAssignment_joinDoubled (X : Finset I)
    (a : ∀ i, V i) (b : LocalVertices V (Finset.univ \ X)) :
    doubledLeftAssignment X (joinDoubled X a b) = a := rfl

@[simp] theorem doubledOutsideAssignment_joinDoubled (X : Finset I)
    (a : ∀ i, V i) (b : LocalVertices V (Finset.univ \ X)) :
    doubledOutsideAssignment X (joinDoubled X a b) = b := rfl

@[simp] theorem joinDoubled_assignments (X : Finset I)
    (a : ∀ j : DoubleIndex X, V (doubledType X j)) :
    joinDoubled X (doubledLeftAssignment X a) (doubledOutsideAssignment X a) = a := by
  funext j
  cases j <;> rfl

@[simp] theorem doubledRightAssignment_joinDoubled (X : Finset I)
    (a : ∀ i, V i) (b : LocalVertices V (Finset.univ \ X)) :
    doubledRightAssignment X (joinDoubled X a b) =
      joinGlobal X (globalRestrict a X) b := rfl

/-- Splitting doubled assignments preserves all coordinates, including
outside coordinates which belong to no imposed relation. -/
def doubledAssignmentEquiv (X : Finset I) :
    (∀ j : DoubleIndex X, V (doubledType X j)) ≃
      (∀ i, V i) × LocalVertices V (Finset.univ \ X) where
  toFun a := (doubledLeftAssignment X a, doubledOutsideAssignment X a)
  invFun p := joinDoubled X p.1 p.2
  left_inv := joinDoubled_assignments X
  right_inv _ := rfl

variable [∀ i, Fintype (V i)]

/-- The doubled full volume has one shared and two outside factors. -/
theorem card_doubled_assignments (X : Finset I) :
    Fintype.card (∀ j : DoubleIndex X, V (doubledType X j)) =
      Fintype.card (LocalVertices V X) *
        Fintype.card (LocalVertices V (Finset.univ \ X)) ^ 2 := by
  rw [Fintype.card_congr (doubledAssignmentEquiv (V := V) X), Fintype.card_prod,
    card_global_eq_mul (V := V) X]
  ring

/-- Both original assignments satisfy the same actual constraints. -/
def doubledAssignmentDomain (A : Finset (∀ i, V i)) (X : Finset I) :
    Finset (∀ j : DoubleIndex X, V (doubledType X j)) :=
  Finset.univ.filter fun a =>
    doubledLeftAssignment X a ∈ A ∧ doubledRightAssignment X a ∈ A

@[simp] theorem mem_doubledAssignmentDomain (A : Finset (∀ i, V i)) (X : Finset I)
    (a : ∀ j : DoubleIndex X, V (doubledType X j)) :
    a ∈ doubledAssignmentDomain A X ↔
      doubledLeftAssignment X a ∈ A ∧ doubledRightAssignment X a ∈ A := by
  simp only [doubledAssignmentDomain, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Exact double-fiber counting, with no nonemptiness assumptions. -/
theorem card_doubledAssignmentDomain (A : Finset (∀ i, V i)) (X : Finset I) :
    (doubledAssignmentDomain A X).card =
      ∑ b : LocalVertices V (Finset.univ \ X),
        ∑ c : LocalVertices V (Finset.univ \ X),
          (fiber A X b ∩ fiber A X c).card := by
  let S := Finset.univ.sigma fun p :
      LocalVertices V (Finset.univ \ X) × LocalVertices V (Finset.univ \ X) =>
        fiber A X p.1 ∩ fiber A X p.2
  have heq : (doubledAssignmentDomain A X).card = S.card := by
    apply Finset.card_bij (fun a _ =>
      ⟨(globalRestrict (doubledLeftAssignment X a) (Finset.univ \ X),
          doubledOutsideAssignment X a),
        globalRestrict (doubledLeftAssignment X a) X⟩)
    · intro a ha
      obtain ⟨hl, hr⟩ := (mem_doubledAssignmentDomain A X a).mp ha
      simp only [S, Finset.mem_sigma, Finset.mem_univ, true_and,
        Finset.mem_inter, mem_fiber, joinGlobal_globalRestrict]
      exact ⟨hl, hr⟩
    · intro a _ a' _ heq
      have hp := congrArg (fun t => t.1) heq
      have hc := congrArg (fun t => t.2) heq
      have hb := congrArg Prod.fst hp
      have hd := congrArg Prod.snd hp
      dsimp only at hc hb hd
      have hl : doubledLeftAssignment X a = doubledLeftAssignment X a' := by
        rw [← joinGlobal_globalRestrict X (doubledLeftAssignment X a),
          ← joinGlobal_globalRestrict X (doubledLeftAssignment X a')]
        rw [hc, hb]
      rw [← joinDoubled_assignments X a, ← joinDoubled_assignments X a', hl, hd]
    · intro t ht
      obtain ⟨h1, h2⟩ := (Finset.mem_inter.mp (Finset.mem_sigma.mp ht).2)
      refine ⟨joinDoubled X (joinGlobal X t.2 t.1.1) t.1.2, ?_, ?_⟩
      · apply (mem_doubledAssignmentDomain A X _).mpr
        simp only [doubledLeftAssignment_joinDoubled,
          doubledRightAssignment_joinDoubled, globalRestrict_joinGlobal_left]
        exact ⟨(mem_fiber A X t.1.1 t.2).mp h1,
          (mem_fiber A X t.1.2 t.2).mp h2⟩
      · simp only [doubledLeftAssignment_joinDoubled,
          doubledOutsideAssignment_joinDoubled, globalRestrict_joinGlobal_right,
          globalRestrict_joinGlobal_left]
  rw [heq]
  simp only [S, Finset.card_sigma, Fintype.sum_prod_type]

end SingletonTransfer.Regularity.PartiteComplex
