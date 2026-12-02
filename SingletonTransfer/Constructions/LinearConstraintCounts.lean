module

public import SingletonTransfer.Constructions.LinearConstraintSections
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Sigma
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Summing the genuine rectangular sections of a linear constraint -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.FiniteConstraints

open scoped BigOperators

attribute [local instance] Classical.propDecidable

universe u v w

variable {J : Type u} {V : Type v} [Fintype J] [DecidableEq J]
  [Fintype V] [DecidableEq V]

def solutions (P : (J → V) → Prop) : Finset (J → V) := Finset.univ.filter P

def sectionSolutions (A : Finset J) (P : (J → V) → Prop) (y : Outside A → V) :
    Finset (A → V) := Finset.univ.filter fun x => P (assemble A x y)

omit [DecidableEq V] in
theorem card_solutions_eq_sum_sections (A : Finset J) (P : (J → V) → Prop) :
    (solutions P).card = ∑ y : Outside A → V, (sectionSolutions A P y).card := by
  rw [← Finset.card_sigma]
  apply Finset.card_bij (fun x _ =>
    (⟨fun j : Outside A => x j.val, fun j : A => x j.val⟩ :
      Σ _ : Outside A → V, A → V))
  · intro x hx
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and, sectionSolutions,
      Finset.mem_filter, assemble_restrict]
    exact (Finset.mem_filter.mp hx).2
  · intro x _ z _ h
    have hout := congrArg Sigma.fst h
    have hin := congrArg (fun p : Σ _ : Outside A → V, A → V => p.2) h
    funext j
    by_cases hj : j ∈ A
    · exact congrFun hin ⟨j, hj⟩
    · exact congrFun hout ⟨j, hj⟩
  · intro p hp
    have hp' := Finset.mem_sigma.mp hp
    refine ⟨assemble A p.2 p.1, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp'.2).2⟩, ?_⟩
    apply Sigma.ext
    · funext j
      simp
    · apply heq_of_eq
      funext j
      simp

omit [DecidableEq V] in
theorem card_solutions_eq_sum_sections_real (A : Finset J) (P : (J → V) → Prop) :
    ((solutions P).card : ℝ) =
      ∑ y : Outside A → V, ((sectionSolutions A P y).card : ℝ) := by
  exact_mod_cast card_solutions_eq_sum_sections A P

/-- The lower rectangle condition uses the actual finite relation and every
choice of its coordinate sets. -/
def RectangleLower (A : Finset J) (R : Finset (A → V)) (p ζ : ℝ) : Prop :=
  ∀ Z : A → Finset V, p * (Fintype.piFinset Z).card -
    ζ * (Fintype.card V : ℝ) ^ A.card ≤ (R ∩ Fintype.piFinset Z).card

omit [Fintype J] [DecidableEq J] [Fintype V] [DecidableEq V] in
theorem supportedOn_local_relation (A : Finset J) (R : Finset (A → V)) :
    SupportedOn A (fun x : J → V => (fun i : A => x i.val) ∈ R) := by
  intro x y hxy
  have heq : (fun i : A => x i.val) = (fun i : A => y i.val) :=
    funext fun i => hxy i.val i.property
  change (fun i : A => x i.val) ∈ R ↔ (fun i : A => y i.val) ∈ R
  rw [heq]

variable [Nonempty V]

/-- One linear constraint costs at most one ambient-normalized error. -/
theorem count_insert_constraint {B : Type w}
    (A : Finset J) (hA : A.Nonempty) (R : Finset (A → V)) {p ζ : ℝ}
    (hR : RectangleLower A R p ζ) (D : B → Finset J)
    (P : B → (J → V) → Prop) (hP : ∀ b, SupportedOn (D b) (P b))
    (hinter : ∀ b, ((D b) ∩ A).card ≤ 1) :
    p * (solutions (fun x => ∀ b, P b x)).card -
      ζ * (Fintype.card V : ℝ) ^ Fintype.card J ≤
        (solutions (fun x => (∀ b, P b x) ∧ (fun i : A => x i.val) ∈ R)).card := by
  let Q : (J → V) → Prop := fun x => ∀ b, P b x
  let Q' : (J → V) → Prop := fun x => Q x ∧ (fun i : A => x i.val) ∈ R
  have hlocal (y : Outside A → V) :
      p * (sectionSolutions A Q y).card - ζ * (Fintype.card V : ℝ) ^ A.card ≤
        (sectionSolutions A Q' y).card := by
    obtain ⟨Z, hZ⟩ := exists_rectangular_section A hA D P hP hinter y
    have h₀ : sectionSolutions A Q y = Fintype.piFinset Z := by
      ext x
      simp only [sectionSolutions, Finset.mem_filter, Finset.mem_univ, true_and,
        Fintype.mem_piFinset]
      exact hZ x
    have h₁ : sectionSolutions A Q' y = R ∩ Fintype.piFinset Z := by
      ext x
      simp only [sectionSolutions, Finset.mem_filter, Finset.mem_univ, true_and,
        Q', Q, assemble_inside, Finset.mem_inter, Fintype.mem_piFinset]
      rw [hZ x]
      exact and_comm
    rw [h₀, h₁]
    exact hR Z
  have hsum := Finset.sum_le_sum (fun y (_ : y ∈ Finset.univ) => hlocal y)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  rw [← card_solutions_eq_sum_sections_real A Q,
    ← card_solutions_eq_sum_sections_real A Q'] at hsum
  have hcard : A.card + Fintype.card (Outside A) = Fintype.card J := by
    change A.card + Fintype.card {j : J // ¬ j ∈ A} = Fintype.card J
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
    exact Nat.add_sub_of_le (Finset.card_le_univ A)
  have herror : (∑ _y : Outside A → V, ζ * (Fintype.card V : ℝ) ^ A.card) =
      ζ * (Fintype.card V : ℝ) ^ Fintype.card J := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, nsmul_eq_mul,
      Nat.cast_pow]
    calc
      (Fintype.card V : ℝ) ^ Fintype.card (Outside A) *
          (ζ * (Fintype.card V : ℝ) ^ A.card) =
          ζ * ((Fintype.card V : ℝ) ^ A.card *
            (Fintype.card V : ℝ) ^ Fintype.card (Outside A)) := by ring
      _ = _ := by rw [← pow_add, hcard]
  rw [herror] at hsum
  exact hsum

end SingletonTransfer.FiniteConstraints
