module

public import SingletonTransfer.Constructions.LinearConstraints
public import SingletonTransfer.Weighted.AlignedSampling
public import SingletonTransfer.Weighted.SetSections
public import SingletonTransfer.Weighted.BoxMean

/-!
# Typed probability counts for linear constraints

Different variables may have different probability distributions on the
same finite vertex set. Exact product-measure sections make each remaining
linear constraint a rectangle. Consequently the lower count has one
absolute probability error per constraint, independent of the sizes of
the supporting vertex cells.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.FiniteConstraints

open scoped BigOperators
open WeightedKernel

universe u v w z

attribute [local instance] Classical.propDecidable

variable {J : Type u} {V : Type v} [Fintype J] [DecidableEq J]
  [Fintype V] [DecidableEq V]

/-- Exact reassembly of the coordinates on a support and its complement. -/
def assembleEquiv (A : Finset J) : (A → V) × (Outside A → V) ≃ (J → V) where
  toFun p := assemble A p.1 p.2
  invFun x := (fun i => x i.val, fun i => x i.val)
  left_inv p := by
    apply Prod.ext <;> funext i <;> simp
  right_inv x := assemble_restrict A x

omit [Fintype V] [DecidableEq V] in
/-- Independent coordinate weights split exactly over any actual support. -/
theorem piWeight_assemble (μ : J → V → ℝ) (A : Finset J)
    (x : A → V) (y : Outside A → V) :
    piWeight μ (assemble A x y) =
      piWeight (fun i : A => μ i.val) x *
        piWeight (fun i : Outside A => μ i.val) y := by
  unfold piWeight
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun j => j ∈ A)]
  simp only [assemble_inside, assemble_outside]
  congr 1
  all_goals
    apply Finset.prod_congr
    · ext i
      simp only [Finset.mem_univ]
    · intro i _
      rfl

omit [DecidableEq V] in
/-- Finite Fubini with the outside assignment chosen first. -/
theorem mean_assemble (μ : J → V → ℝ) (A : Finset J) (g : (J → V) → ℝ) :
    mean (piWeight μ) g =
      mean (piWeight (fun i : Outside A => μ i.val)) (fun y =>
        mean (piWeight (fun i : A => μ i.val)) (fun x => g (assemble A x y))) := by
  have he := (assembleEquiv (V := V) A).sum_comp (fun x => piWeight μ x * g x)
  change (∑ p : (A → V) × (Outside A → V),
    piWeight μ (assemble A p.1 p.2) * g (assemble A p.1 p.2)) = mean (piWeight μ) g at he
  rw [← he, Fintype.sum_prod_type]
  simp only [piWeight_assemble, mean, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro x _
  ring

omit [DecidableEq V] in
/-- Actual solution probability is the average actual section probability. -/
theorem mass_solutions_eq_mean_sections (μ : J → V → ℝ) (A : Finset J)
    (P : (J → V) → Prop) :
    mass (piWeight μ) (solutions P) =
      mean (piWeight (fun i : Outside A => μ i.val)) (fun y =>
        mass (piWeight (fun i : A => μ i.val)) (sectionSolutions A P y)) := by
  rw [← mean_indicator, mean_assemble μ A]
  apply Finset.sum_congr rfl
  intro y _
  congr 1
  change mean (piWeight (fun i : A => μ i.val))
    (fun x => indicator (solutions P) (assemble A x y)) =
      mass (piWeight (fun i : A => μ i.val)) (sectionSolutions A P y)
  rw [← mean_indicator]
  congr 1
  funext x
  simp only [indicator, solutions, sectionSolutions, Finset.mem_filter,
    Finset.mem_univ, true_and]

/-- Relative rectangular lower bounds in the actual coordinate measures. -/
def WeightedRectangleLower (μ : J → V → ℝ) (A : Finset J)
    (R : Finset (A → V)) (p ζ : ℝ) : Prop :=
  ∀ Z : A → Finset V,
    p * mass (piWeight (fun i : A => μ i.val)) (Fintype.piFinset Z) - ζ ≤
      mass (piWeight (fun i : A => μ i.val)) (R ∩ Fintype.piFinset Z)

variable [Nonempty V]

/-- One actual linear constraint costs one absolute probability error. -/
theorem mass_insert_constraint {B : Type w}
    (μ : J → V → ℝ) (hμ : ∀ j, Palette.IsProbabilityWeight (μ j))
    (A : Finset J) (hA : A.Nonempty) (R : Finset (A → V)) {p ζ : ℝ}
    (hR : WeightedRectangleLower μ A R p ζ) (D : B → Finset J)
    (P : B → (J → V) → Prop) (hP : ∀ b, SupportedOn (D b) (P b))
    (hinter : ∀ b, ((D b) ∩ A).card ≤ 1) :
    p * mass (piWeight μ) (solutions (fun x => ∀ b, P b x)) - ζ ≤
      mass (piWeight μ) (solutions (fun x => (∀ b, P b x) ∧
        (fun i : A => x i.val) ∈ R)) := by
  let Q : (J → V) → Prop := fun x => ∀ b, P b x
  let Q' : (J → V) → Prop := fun x => Q x ∧ (fun i : A => x i.val) ∈ R
  have hlocal (y : Outside A → V) :
      p * mass (piWeight (fun i : A => μ i.val)) (sectionSolutions A Q y) - ζ ≤
        mass (piWeight (fun i : A => μ i.val)) (sectionSolutions A Q' y) := by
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
  have hprob := isProbabilityWeight_pi (fun j : Outside A => hμ j.val)
  have hsum := mean_mono hprob.1 hlocal
  rw [mean_sub, mean_const_mul, mean_const hprob,
    ← mass_solutions_eq_mean_sections μ A Q,
    ← mass_solutions_eq_mean_sections μ A Q'] at hsum
  exact hsum

variable {B : Type w} {E : Type z} [DecidableEq E]

/-- Simultaneous linear constraints retain a positive typed probability,
with no dependence on the masses of the supporting vertex cells. -/
theorem mass_linear_constraints_lower
    (μ : J → V → ℝ) (hμ : ∀ j, Palette.IsProbabilityWeight (μ j))
    (D : B → Finset J) (P : B → (J → V) → Prop)
    (hP : ∀ b, SupportedOn (D b) (P b))
    (A : E → Finset J) (R : ∀ e, Finset (A e → V))
    (hA : ∀ e, (A e).Nonempty)
    (hlinear : ∀ e e', e ≠ e' → ((A e) ∩ A e').card ≤ 1)
    (hcore : ∀ b e, ((D b) ∩ A e).card ≤ 1)
    {p ζ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hζ : 0 ≤ ζ)
    (hR : ∀ e, WeightedRectangleLower μ (A e) (R e) p ζ) (T : Finset E) :
    p ^ T.card * mass (piWeight μ) (solutions (fun x => ∀ b, P b x)) -
      (T.card : ℝ) * ζ ≤ mass (piWeight μ) (constrainedSolutions P A R T) := by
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
      | inr i => exact hlinear i.val e (fun h => he (h ▸ i.property))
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
      simp only [solutions, constrainedSolutions, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hpoint x
    have h₁ : solutions (fun x => (∀ b, P' b x) ∧
        (fun j : A e => x j.val) ∈ R e) = constrainedSolutions P A R (insert e T) := by
      ext x
      simp only [solutions, constrainedSolutions, Finset.mem_filter, Finset.mem_univ, true_and]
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
    have hstep := mass_insert_constraint μ hμ (A e) (hA e) (R e) (hR e) D' P' hP' hinter
    rw [h₀, h₁] at hstep
    have hscale := mul_le_mul_of_nonneg_left ih hp0
    have hcost := mul_le_mul_of_nonneg_right hp1 (mul_nonneg (Nat.cast_nonneg T.card) hζ)
    rw [Finset.card_insert_of_notMem he, Nat.cast_add, Nat.cast_one, pow_succ]
    nlinarith only [hstep, hscale, hcost]

end SingletonTransfer.FiniteConstraints
