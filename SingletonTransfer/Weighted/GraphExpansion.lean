module

public import SingletonTransfer.Weighted.Kernel
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Card

/-!
# Finite independent-neighborhood expansion

This denominator-free formulation is the invariant in the finite product
proof of Tóth's tensor independent-set theorem. All neighborhoods and their
coordinate sections are actual finite sets.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.GraphExpansion

open scoped BigOperators

attribute [local instance] Classical.propDecidable

universe u v

variable {X : Type u} {Y : Type v} [Fintype X] [Fintype Y]
  [DecidableEq X] [DecidableEq Y]

def Independent (G : X → X → Prop) (U : Finset X) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, ¬ G x y

def neighbors (G : X → X → Prop) (U : Finset X) : Finset X :=
  Finset.univ.filter fun x => ∃ y ∈ U, G x y

omit [DecidableEq X] in
@[simp] theorem mem_neighbors (G : X → X → Prop) (U : Finset X) (x : X) :
    x ∈ neighbors G U ↔ ∃ y ∈ U, G x y := by simp [neighbors]

def Expansion (G : X → X → Prop) (b : ℝ) : Prop :=
  ∀ U : Finset X, Independent G U → b * U.card ≤ ((neighbors G U).card : ℝ)

def product (G : X → X → Prop) (H : Y → Y → Prop) :
    (X × Y) → (X × Y) → Prop := fun x y => G x.1 y.1 ∧ H x.2 y.2

def leftFiber (U : Finset (X × Y)) (y : Y) : Finset X :=
  Finset.univ.filter fun x => (x, y) ∈ U

def rightFiber (U : Finset (X × Y)) (x : X) : Finset Y :=
  Finset.univ.filter fun y => (x, y) ∈ U

omit [Fintype Y] in
@[simp] theorem mem_leftFiber (U : Finset (X × Y)) (y : Y) (x : X) :
    x ∈ leftFiber U y ↔ (x, y) ∈ U := by simp [leftFiber]

omit [Fintype X] in
@[simp] theorem mem_rightFiber (U : Finset (X × Y)) (x : X) (y : Y) :
    y ∈ rightFiber U x ↔ (x, y) ∈ U := by simp [rightFiber]

def leftNeighbors (G : X → X → Prop) (U : Finset (X × Y)) : Finset (X × Y) :=
  Finset.univ.filter fun z => ∃ x, (x, z.2) ∈ U ∧ G z.1 x

def rightNeighbors (H : Y → Y → Prop) (U : Finset (X × Y)) : Finset (X × Y) :=
  Finset.univ.filter fun z => ∃ y, (z.1, y) ∈ U ∧ H z.2 y

@[simp] theorem mem_leftNeighbors (G : X → X → Prop) (U : Finset (X × Y))
    (z : X × Y) : z ∈ leftNeighbors G U ↔ ∃ x, (x, z.2) ∈ U ∧ G z.1 x := by
  simp [leftNeighbors]

@[simp] theorem mem_rightNeighbors (H : Y → Y → Prop) (U : Finset (X × Y))
    (z : X × Y) : z ∈ rightNeighbors H U ↔ ∃ y, (z.1, y) ∈ U ∧ H z.2 y := by
  simp [rightNeighbors]

theorem card_eq_sum_leftFiber (U : Finset (X × Y)) : U.card = ∑ y, (leftFiber U y).card := by
  calc
    U.card = ∑ z : X × Y, if z ∈ U then (1 : ℕ) else 0 := by simp
    _ = ∑ y : Y, ∑ x : X, if (x, y) ∈ U then 1 else 0 := Fintype.sum_prod_type_right _
    _ = _ := by simp [leftFiber]

theorem card_eq_sum_rightFiber (U : Finset (X × Y)) : U.card = ∑ x, (rightFiber U x).card := by
  calc
    U.card = ∑ z : X × Y, if z ∈ U then (1 : ℕ) else 0 := by simp
    _ = ∑ x : X, ∑ y : Y, if (x, y) ∈ U then 1 else 0 := Fintype.sum_prod_type _
    _ = _ := by simp [rightFiber]

@[simp] theorem leftFiber_leftNeighbors (G : X → X → Prop) (U : Finset (X × Y)) (y : Y) :
    leftFiber (leftNeighbors G U) y = neighbors G (leftFiber U y) := by
  ext x
  simp

@[simp] theorem rightFiber_rightNeighbors (H : Y → Y → Prop) (U : Finset (X × Y)) (x : X) :
    rightFiber (rightNeighbors H U) x = neighbors H (rightFiber U x) := by
  ext y
  simp

theorem Expansion.left {G : X → X → Prop} {b : ℝ} (hG : Expansion G b)
    (U : Finset (X × Y)) (hind : ∀ y, Independent G (leftFiber U y)) :
    b * U.card ≤ ((leftNeighbors G U).card : ℝ) := by
  rw [card_eq_sum_leftFiber U, card_eq_sum_leftFiber (leftNeighbors G U),
    Nat.cast_sum, Nat.cast_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun y _ => by simpa using hG (leftFiber U y) (hind y)

theorem Expansion.right {H : Y → Y → Prop} {b : ℝ} (hH : Expansion H b)
    (U : Finset (X × Y)) (hind : ∀ x, Independent H (rightFiber U x)) :
    b * U.card ≤ ((rightNeighbors H U).card : ℝ) := by
  rw [card_eq_sum_rightFiber U, card_eq_sum_rightFiber (rightNeighbors H U),
    Nat.cast_sum, Nat.cast_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun x _ => by simpa using hH (rightFiber U x) (hind x)

omit [DecidableEq X] in
theorem Independent.disjoint_neighbors {G : X → X → Prop} {U : Finset X}
    (hind : Independent G U) : Disjoint U (neighbors G U) := by
  apply Finset.disjoint_left.mpr
  intro x hx hn
  obtain ⟨y, hy, hxy⟩ := (mem_neighbors G U x).mp hn
  exact hind x hx y hy hxy

theorem Independent.card_add_neighbors_le {G : X → X → Prop} {U : Finset X}
    (hind : Independent G U) : U.card + (neighbors G U).card ≤ Fintype.card X := by
  rw [← Finset.card_union_of_disjoint hind.disjoint_neighbors]
  exact Finset.card_le_univ _

end SingletonTransfer.GraphExpansion
