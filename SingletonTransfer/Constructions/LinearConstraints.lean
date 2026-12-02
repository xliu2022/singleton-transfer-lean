module

public import SingletonTransfer.Constructions.LinearConstraintCounts

/-!
# Positive counts after finitely many linear constraints

Each relation is imposed on its actual support.  Pairwise linearity makes
every replacement a rectangular section, and finite induction accumulates
at most one ambient-normalized error per imposed constraint.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.FiniteConstraints

open scoped BigOperators

attribute [local instance] Classical.propDecidable

universe u v w z

variable {J : Type u} {V : Type v} [Fintype J] [DecidableEq J]
  [Fintype V] [DecidableEq V] [Nonempty V]
  {B : Type w} {E : Type z} [DecidableEq E]

def constrainedSolutions (P : B → (J → V) → Prop) (A : E → Finset J)
    (R : ∀ e, Finset (A e → V)) (T : Finset E) : Finset (J → V) :=
  solutions fun x => (∀ b, P b x) ∧
    ∀ e ∈ T, (fun i : A e => x i.val) ∈ R e

theorem count_linear_constraints_lower (D : B → Finset J) (P : B → (J → V) → Prop)
    (hP : ∀ b, SupportedOn (D b) (P b))
    (A : E → Finset J) (R : ∀ e, Finset (A e → V))
    (hA : ∀ e, (A e).Nonempty)
    (hlinear : ∀ e e', e ≠ e' → ((A e) ∩ A e').card ≤ 1)
    (hcore : ∀ b e, ((D b) ∩ A e).card ≤ 1)
    {p ζ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hζ : 0 ≤ ζ)
    (hR : ∀ e, RectangleLower (A e) (R e) p ζ) (T : Finset E) :
    p ^ T.card * (solutions (fun x => ∀ b, P b x)).card -
      (T.card : ℝ) * ζ * (Fintype.card V : ℝ) ^ Fintype.card J ≤
        (constrainedSolutions P A R T).card := by
  induction T using Finset.induction_on with
  | empty => simp [constrainedSolutions, solutions]
  | @insert e T he ih =>
    let D' : B ⊕ T → Finset J := Sum.elim D (fun i => A i.val)
    let P' : (B ⊕ T) → (J → V) → Prop := Sum.elim P
      (fun i x => (fun j : A i.val => x j.val) ∈ R i.val)
    have hP' : ∀ b, SupportedOn (D' b) (P' b) := by
      intro b
      cases b with
      | inl b => exact hP b
      | inr i => exact supportedOn_local_relation (A i.val) (R i.val)
    have hinter : ∀ b, ((D' b) ∩ A e).card ≤ 1 := by
      intro b
      cases b with
      | inl b => exact hcore b e
      | inr i =>
        exact hlinear i.val e (fun h => he (h ▸ i.property))
    have hpoint (x : J → V) : (∀ b, P' b x) ↔
        (∀ b, P b x) ∧ ∀ i ∈ T, (fun j : A i => x j.val) ∈ R i := by
      constructor
      · intro hx
        exact ⟨fun b => hx (Sum.inl b), fun i hi => hx (Sum.inr ⟨i, hi⟩)⟩
      · intro hx b
        cases b with
        | inl b => exact hx.1 b
        | inr i => exact hx.2 i.val i.property
    have h₀ : solutions (fun x => ∀ b, P' b x) = constrainedSolutions P A R T := by
      ext x
      simp only [solutions, constrainedSolutions, Finset.mem_filter, Finset.mem_univ,
        true_and]
      exact hpoint x
    have h₁ : solutions (fun x => (∀ b, P' b x) ∧
        (fun j : A e => x j.val) ∈ R e) = constrainedSolutions P A R (insert e T) := by
      ext x
      simp only [solutions, constrainedSolutions, Finset.mem_filter, Finset.mem_univ,
        true_and]
      rw [hpoint x]
      constructor
      · rintro ⟨⟨hx, hT⟩, he'⟩
        refine ⟨hx, ?_⟩
        intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact he'
        · exact hT i hi
      · rintro ⟨hx, hT⟩
        exact ⟨⟨hx, fun i hi => hT i (Finset.mem_insert_of_mem hi)⟩,
          hT e (Finset.mem_insert_self _ _)⟩
    have hstep := count_insert_constraint (A e) (hA e) (R e) (hR e) D' P' hP' hinter
    rw [h₀, h₁] at hstep
    have hscale := mul_le_mul_of_nonneg_left ih hp0
    have hcost := mul_le_mul_of_nonneg_right hp1
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg T.card) hζ)
        (pow_nonneg (Nat.cast_nonneg (Fintype.card V)) (Fintype.card J)))
    rw [Finset.card_insert_of_notMem he, Nat.cast_add, Nat.cast_one, pow_succ]
    nlinarith

end SingletonTransfer.FiniteConstraints
