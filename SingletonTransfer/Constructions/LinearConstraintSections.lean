module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Card
public import Mathlib.Logic.Equiv.Prod

/-!
# Exact rectangular sections of linearly intersecting constraints

After fixing the variables outside one constraint, every other constraint
that meets it in at most one variable becomes a one-variable test.  The
resulting section is therefore an actual rectangle, with no representation
assumption or analytic layer-cake argument.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.FiniteConstraints

universe u v w

attribute [local instance] Classical.propDecidable

variable {J : Type u} {V : Type v} [Fintype J] [DecidableEq J]

def SupportedOn (D : Finset J) (P : (J → V) → Prop) : Prop :=
  ∀ x y : J → V, (∀ j ∈ D, x j = y j) → (P x ↔ P y)

abbrev Outside (A : Finset J) := {j : J // j ∉ A}

def assemble (A : Finset J) (x : A → V) (y : Outside A → V) : J → V :=
  fun j => if hj : j ∈ A then x ⟨j, hj⟩ else y ⟨j, hj⟩

omit [Fintype J] in
@[simp] theorem assemble_inside (A : Finset J) (x : A → V) (y : Outside A → V) (i : A) :
    assemble A x y i.val = x i := by simp [assemble, i.property]

omit [Fintype J] in
@[simp] theorem assemble_outside (A : Finset J) (x : A → V) (y : Outside A → V)
    (i : Outside A) : assemble A x y i.val = y i := by simp [assemble, i.property]

omit [Fintype J] in
@[simp] theorem assemble_restrict (A : Finset J) (x : J → V) :
    assemble A (fun j => x j.val) (fun j => x j.val) = x := by
  funext j
  by_cases hj : j ∈ A <;> simp [assemble, hj]

omit [Fintype J] in
theorem assemble_injective (A : Finset J) :
    Function.Injective (fun p : (A → V) × (Outside A → V) => assemble A p.1 p.2) := by
  intro x y h
  apply Prod.ext
  · funext i
    simpa using congrFun h i.val
  · funext i
    simpa using congrFun h i.val

omit [Fintype J] in
/-- A support meeting `A` in at most one point is controlled by one chosen
coordinate of `A`, even when the intersection is empty. -/
theorem exists_control_coordinate (A D : Finset J) (hA : A.Nonempty)
    (hD : (D ∩ A).card ≤ 1) :
    ∃ i : A, ∀ j ∈ D, j ∈ A → j = i.val := by
  by_cases h : (D ∩ A).Nonempty
  · obtain ⟨i, hi⟩ := h
    refine ⟨⟨i, (Finset.mem_inter.mp hi).2⟩, ?_⟩
    intro j hjD hjA
    exact Finset.card_le_one.mp hD j (Finset.mem_inter.mpr ⟨hjD, hjA⟩) i hi
  · obtain ⟨i, hi⟩ := hA
    refine ⟨⟨i, hi⟩, ?_⟩
    intro j hjD hjA
    exact False.elim (h ⟨j, Finset.mem_inter.mpr ⟨hjD, hjA⟩⟩)

variable [Fintype V] [DecidableEq V] [Nonempty V]

omit [Fintype J] [DecidableEq V] in
/-- With the outside assignment fixed, a family of constraints whose supports
meet `A` in at most one vertex cuts out a concrete product of vertex sets. -/
theorem exists_rectangular_section {B : Type w}
    (A : Finset J) (hA : A.Nonempty) (D : B → Finset J)
    (P : B → (J → V) → Prop) (hP : ∀ b, SupportedOn (D b) (P b))
    (hinter : ∀ b, ((D b) ∩ A).card ≤ 1) (y : Outside A → V) :
    ∃ Z : A → Finset V, ∀ x : A → V,
      (∀ b, P b (assemble A x y)) ↔ ∀ i, x i ∈ Z i := by
  choose control hcontrol using fun b => exists_control_coordinate A (D b) hA (hinter b)
  let v₀ : V := Classical.choice inferInstance
  let Z : A → Finset V := fun i => Finset.univ.filter fun v =>
    ∀ b, control b = i → P b (assemble A (Function.update (fun _ => v₀) i v) y)
  have hfocus (b : B) (x : A → V) :
      P b (assemble A x y) ↔
        P b (assemble A (Function.update (fun _ => v₀) (control b) (x (control b))) y) := by
    apply hP b
    intro j hj
    by_cases hjA : j ∈ A
    · have heq := hcontrol b j hj hjA
      subst j
      simp
    · simp [assemble, hjA]
  refine ⟨Z, ?_⟩
  intro x
  constructor
  · intro hx i
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    intro b hbi
    subst i
    exact (hfocus b x).mp (hx b)
  · intro hx b
    apply (hfocus b x).mpr
    exact (Finset.mem_filter.mp (hx (control b))).2 b rfl

end SingletonTransfer.FiniteConstraints
