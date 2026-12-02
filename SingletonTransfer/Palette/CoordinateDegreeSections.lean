module

public import SingletonTransfer.Palette.CoordinateDegreePushforward
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Exact section sums for coordinate degrees

Deleting the prescribed coordinate gives a genuine bijection between
its allowed tuples and the remaining coordinate assignments. In arity
three the conditional degree is therefore an explicit double sum, in
the original coordinate order and without a symmetry assumption.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Palette

open scoped BigOperators

universe u

variable {k : ℕ} {V : Type u}

attribute [local instance] Classical.propDecidable

theorem prod_erase_insertNth (w : V → ℝ) (s : Fin (k + 1)) (x : V)
    (t : Fin k → V) :
    (∏ i ∈ Finset.univ.erase s, w (Fin.insertNth (α := fun _ => V) s x t i)) =
      ∏ i, w (t i) := by
  classical
  calc
    _ = ∏ i : {i : Fin (k + 1) // i ≠ s},
        w (Fin.insertNth (α := fun _ => V) s x t i.val) :=
      Finset.prod_subtype _ (by intro i; simp) _
    _ = ∏ i : Fin k, w (Fin.insertNth (α := fun _ => V) s x t (s.succAbove i)) :=
      ((finSuccAboveEquiv s).prod_comp
        (fun i : {i : Fin (k + 1) // i ≠ s} =>
          w (Fin.insertNth (α := fun _ => V) s x t i.val))).symm
    _ = _ := by simp only [Fin.insertNth_apply_succAbove]

variable [Fintype V]

/-- Fixing one coordinate leaves exactly the original allowed section. -/
theorem conditionalDegree_eq_section (P : Palette (k + 1) V) (w : V → ℝ)
    (s : Fin (k + 1)) (x : V) :
    conditionalDegree P w s x =
      ∑ t : Fin k → V, if Fin.insertNth s x t ∈ P.tuples then ∏ i, w (t i) else 0 := by
  classical
  have hfull : conditionalDegree P w s x =
      ∑ t : Fin (k + 1) → V,
        if t ∈ P.tuples then
          (if t s = x then ∏ i ∈ Finset.univ.erase s, w (t i) else 0) else 0 := by
    simp [conditionalDegree]
  rw [hfull, ← (Fin.insertNthEquiv (fun _ : Fin (k + 1) => V) s).sum_comp]
  simp only [Fin.insertNthEquiv_apply, Fin.insertNth_apply_same, prod_erase_insertNth]
  rw [Fintype.sum_prod_type_right]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.sum_eq_single x]
  · simp only [↓reduceIte]
    rfl
  · intro y _ hy
    simp [hy]
  · simp

/-- The actual two-coordinate section in a ternary palette. -/
theorem conditionalDegree_three_eq (P : Palette 3 V) (w : V → ℝ)
    (s : Fin 3) (x : V) :
    conditionalDegree P w s x =
      ∑ y : V, ∑ z : V,
        if Fin.insertNth s x ![y, z] ∈ P.tuples then w y * w z else 0 := by
  rw [conditionalDegree_eq_section]
  rw [← (finTwoArrowEquiv V).symm.sum_comp]
  simp only [finTwoArrowEquiv_symm_apply, Fin.prod_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Fintype.sum_prod_type]

end SingletonTransfer.Palette
