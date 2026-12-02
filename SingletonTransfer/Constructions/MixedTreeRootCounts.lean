module

public import SingletonTransfer.Constructions.MixedTreeSupports
public import SingletonTransfer.Theorems.DenseCopies
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-! # Exact independent root-copy counts, with all root vertices retained -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.MixedTree

open KGraph FiniteConstraints
open scoped BigOperators

attribute [local instance] Classical.propDecidable

universe u v

variable {s n f L : ℕ} {ι : Type u} {V : Type v} [Fintype V] [DecidableEq V]

def rootAssignmentEquiv (e : Fin L × Fin f ≃ Fin n) :
    (RootIndex s L → Fin f → V) ≃ (Fin s × Fin n → V) where
  toFun y z := y (z.1, (e.symm z.2).1) (e.symm z.2).2
  invFun x b v := x (b.1, e (b.2, v))
  left_inv y := by funext b v; simp
  right_inv x := by
    funext z
    change x (z.1, e (e.symm z.2)) = x z
    simp

def rootPredicate (F : ι → KGraph (s + 1) (Fin f)) (G : KGraph (s + 1) V)
    (e : Fin L × Fin f ≃ Fin n) (ω : RootIndex s L → ι)
    (b : RootIndex s L) (x : Fin s × Fin n → V) : Prop :=
  (fun v => x (b.1, e (b.2, v))) ∈ embeddingFunctions (F (ω b)) G

theorem rootPredicate_supported (F : ι → KGraph (s + 1) (Fin f))
    (G : KGraph (s + 1) V) (e : Fin L × Fin f ≃ Fin n) (ω : RootIndex s L → ι)
    (b : RootIndex s L) : SupportedOn (rootBlock e b) (rootPredicate F G e ω b) := by
  intro x y hxy
  have heq : (fun v => x (b.1, e (b.2, v))) = fun v => y (b.1, e (b.2, v)) := by
    funext v
    exact hxy _ (Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩)
  simp only [rootPredicate, heq]

theorem root_solutions_eq (F : ι → KGraph (s + 1) (Fin f))
    (G : KGraph (s + 1) V) (e : Fin L × Fin f ≃ Fin n) (ω : RootIndex s L → ι) :
    solutions (fun x => ∀ b, rootPredicate F G e ω b x) =
      (Fintype.piFinset fun b => embeddingFunctions (F (ω b)) G).image
        (rootAssignmentEquiv (s := s) e) := by
  ext x
  simp only [solutions, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hx
    refine Finset.mem_image.mpr ⟨(rootAssignmentEquiv (s := s) e).symm x, ?_,
      (rootAssignmentEquiv (s := s) e).apply_symm_apply x⟩
    exact Fintype.mem_piFinset.mpr hx
  · intro hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    intro b
    have hb := Fintype.mem_piFinset.mp hy b
    simpa [rootPredicate, rootAssignmentEquiv] using hb

theorem card_root_solutions (F : ι → KGraph (s + 1) (Fin f))
    (G : KGraph (s + 1) V) (e : Fin L × Fin f ≃ Fin n) (ω : RootIndex s L → ι) :
    (solutions (fun x => ∀ b, rootPredicate F G e ω b x)).card =
      ∏ b, (embeddingFunctions (F (ω b)) G).card := by
  rw [root_solutions_eq, Finset.card_image_of_injective _ (rootAssignmentEquiv e).injective]
  exact Fintype.card_piFinset _

theorem root_solutions_lower (F : ι → KGraph (s + 1) (Fin f))
    (G : KGraph (s + 1) V) (e : Fin L × Fin f ≃ Fin n) (ω : RootIndex s L → ι)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hcopies : ∀ b, δ * (Fintype.card V : ℝ) ^ f ≤
      ((embeddingFunctions (F (ω b)) G).card : ℝ)) :
    δ ^ (s * L) * (Fintype.card V : ℝ) ^ (s * n) ≤
      ((solutions (fun x => ∀ b, rootPredicate F G e ω b x)).card : ℝ) := by
  rw [card_root_solutions, Nat.cast_prod]
  have hprod := Finset.prod_le_prod₀
    (fun (_ : RootIndex s L) (_ : _ ∈ Finset.univ) =>
      mul_nonneg hδ (pow_nonneg (Nat.cast_nonneg (Fintype.card V)) f))
    (fun b (_ : b ∈ Finset.univ) => hcopies b)
  have hn : L * f = n := by simpa using Fintype.card_congr e
  have hexp : f * (s * L) = s * n := by rw [← hn]; ring
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, mul_pow, ← pow_mul, hexp] using hprod

end SingletonTransfer.MixedTree
