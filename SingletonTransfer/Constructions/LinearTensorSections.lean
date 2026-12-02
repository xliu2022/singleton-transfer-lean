module

public import SingletonTransfer.Constructions.WeightedLinearConstraints
public import SingletonTransfer.Regularity.ProductCutFractional

/-!
# Product sections of linearly intersecting bounded tensors

Fixing all variables outside one support leaves each other tensor dependent
on at most one remaining variable. Grouping these actual one-variable
factors gives one bounded coordinate product, including disjoint supports.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.FiniteConstraints

open WeightedKernel Regularity
open scoped BigOperators

universe u v w
attribute [local instance] Classical.propDecidable

variable {J : Type u} {V : Type v} [Fintype J] [DecidableEq J]
  [Fintype V] [Nonempty V]

def RealSupportedOn (D : Finset J) (f : (J → V) → ℝ) : Prop :=
  ∀ x y : J → V, (∀ j ∈ D, x j = y j) → f x = f y

omit [Fintype J] [DecidableEq J] [Fintype V] [Nonempty V] in
theorem realSupportedOn_local (A : Finset J) (f : (A → V) → ℝ) :
    RealSupportedOn A (fun x : J → V => f (fun i : A => x i.val)) := by
  intro x y hxy
  exact congrArg f (funext fun i => hxy i.val i.property)

omit [Fintype J] [Fintype V] in
theorem exists_product_section {B : Type w} [Fintype B]
    (A : Finset J) (hA : A.Nonempty) (D : B → Finset J)
    (P : B → (J → V) → ℝ) (hP : ∀ b, RealSupportedOn (D b) (P b))
    (hbound : ∀ b x, P b x ∈ Set.Icc (0 : ℝ) 1)
    (hinter : ∀ b, ((D b) ∩ A).card ≤ 1) (y : Outside A → V) :
    ∃ g : A → V → ℝ, (∀ i v, g i v ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ x : A → V, (∏ b, P b (assemble A x y)) = ∏ i, g i (x i) := by
  choose control hcontrol using fun b => exists_control_coordinate A (D b) hA (hinter b)
  let v₀ : V := Classical.choice inferInstance
  let g : A → V → ℝ := fun i v => ∏ b ∈ Finset.univ.filter (fun b => control b = i),
    P b (assemble A (Function.update (fun _ => v₀) i v) y)
  have hfocus (b : B) (x : A → V) :
      P b (assemble A x y) =
        P b (assemble A (Function.update (fun _ => v₀) (control b) (x (control b))) y) := by
    apply hP b
    intro j hj
    by_cases hjA : j ∈ A
    · have heq := hcontrol b j hj hjA
      subst j
      simp
    · simp [assemble, hjA]
  refine ⟨g, ?_, ?_⟩
  · intro i v
    exact ⟨Finset.prod_nonneg (fun b _ => (hbound b _).1),
      Finset.prod_le_one₀ (fun b _ => (hbound b _).1) (fun b _ => (hbound b _).2)⟩
  · intro x
    calc
      _ = ∏ b, P b (assemble A
          (Function.update (fun _ => v₀) (control b) (x (control b))) y) :=
        Finset.prod_congr rfl fun b _ => hfocus b x
      _ = ∏ i : A, ∏ b ∈ Finset.univ.filter (fun b => control b = i),
          P b (assemble A (Function.update (fun _ => v₀) (control b) (x (control b))) y) :=
        (Finset.prod_fiberwise Finset.univ control _).symm
      _ = _ := by
        apply Finset.prod_congr rfl
        intro i _
        apply Finset.prod_congr rfl
        intro b hb
        rw [(Finset.mem_filter.mp hb).2]

/-- Replacing one tensor against all other linearly intersecting bounded
factors costs only its actual product-cut error. -/
theorem abs_mean_linear_interaction_le {B : Type w} [Fintype B]
    (μ : J → V → ℝ) (hμ : ∀ j, Palette.IsProbabilityWeight (μ j))
    (A : Finset J) (hA : A.Nonempty) (f : (A → V) → ℝ) {ε : ℝ}
    (hcut : ProductCutBound (fun i : A => μ i.val) f ε)
    (D : B → Finset J) (P : B → (J → V) → ℝ)
    (hP : ∀ b, RealSupportedOn (D b) (P b))
    (hbound : ∀ b x, P b x ∈ Set.Icc (0 : ℝ) 1)
    (hinter : ∀ b, ((D b) ∩ A).card ≤ 1) :
    |mean (piWeight μ) (fun x => f (fun i : A => x i.val) * ∏ b, P b x)| ≤ ε := by
  rw [mean_assemble μ A]
  have hlocal (y : Outside A → V) :
      |mean (piWeight (fun i : A => μ i.val))
        (fun x => f (fun i => assemble A x y i.val) * ∏ b, P b (assemble A x y))| ≤ ε := by
    obtain ⟨g, hg, hfactor⟩ := exists_product_section A hA D P hP hbound hinter y
    simp only [assemble_inside, hfactor]
    rw [← inner_eq_mean_mul]
    exact hcut.fractional g hg
  have hprob := isProbabilityWeight_pi (fun i : Outside A => hμ i.val)
  apply abs_le.mpr
  constructor
  · have h := mean_mono hprob.1 (fun y => (abs_le.mp (hlocal y)).1)
    simpa only [mean_const hprob] using h
  · have h := mean_mono hprob.1 (fun y => (abs_le.mp (hlocal y)).2)
    simpa only [mean_const hprob] using h

end SingletonTransfer.FiniteConstraints
