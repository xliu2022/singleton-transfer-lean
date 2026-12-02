module

public import SingletonTransfer.Palette.Lagrangian
public import Mathlib.Data.Fintype.EquivFin

/-!
# Finite models and class capacities

All finite color types can be represented on `Fin n`, with the original number
of colors retained. This gives a single small type over which class capacities
can be taken; no bound on the number of colors is imposed.
-/

@[expose] public section

namespace SingletonTransfer

structure FinitePalette (k : ℕ) where
  order : ℕ
  palette : Palette k (Fin order)

namespace Palette

universe u
variable {k : ℕ} {V : Type u}

/-- Relabel a palette on the canonical color type of the same cardinality. -/
noncomputable def finiteModel [Fintype V] (P : Palette k V) : FinitePalette k :=
  ⟨Fintype.card V, P.image (Fintype.equivFin V)⟩

@[simp] theorem finiteModel_order [Fintype V] (P : Palette k V) :
    P.finiteModel.order = Fintype.card V := rfl

@[simp] theorem lagrangian_finiteModel [Fintype V] (P : Palette k V) :
    lagrangian P.finiteModel.palette = lagrangian P :=
  lagrangian_image_equiv P (Fintype.equivFin V)

theorem Rainbow.finiteModel [Fintype V] {P : Palette k V} (hP : P.Rainbow) :
    P.finiteModel.palette.Rainbow := hP.image (Fintype.equivFin V).injective

theorem Symmetric.finiteModel [Fintype V] {P : Palette k V} (hP : P.Symmetric) :
    P.finiteModel.palette.Symmetric := hP.image (Fintype.equivFin V)

end Palette

namespace FinitePalette

variable {k : ℕ}

/-- All Lagrangian values in a class of finite models. -/
def values (C : FinitePalette k → Prop) : Set ℝ :=
  {a | ∃ P, C P ∧ Palette.lagrangian P.palette = a}

/-- Supremum over every finite member, with no fixed order bound. -/
noncomputable def capacity (C : FinitePalette k → Prop) : ℝ := sSup (values C)

theorem values_bddAbove (C : FinitePalette k → Prop) : BddAbove (values C) := by
  refine ⟨1, ?_⟩
  rintro a ⟨P, hP, rfl⟩
  exact Palette.lagrangian_le_one _

theorem values_nonempty {C : FinitePalette k → Prop} (hC : ∃ P, C P) :
    (values C).Nonempty := by
  obtain ⟨P, hP⟩ := hC
  exact ⟨_, P, hP, rfl⟩

theorem le_capacity {C : FinitePalette k → Prop} {P : FinitePalette k} (hP : C P) :
    Palette.lagrangian P.palette ≤ capacity C :=
  le_csSup (values_bddAbove C) ⟨P, hP, rfl⟩

theorem capacity_le {C : FinitePalette k → Prop} (hC : ∃ P, C P) {a : ℝ}
    (ha : ∀ P, C P → Palette.lagrangian P.palette ≤ a) : capacity C ≤ a := by
  apply csSup_le (values_nonempty hC)
  rintro b ⟨P, hP, rfl⟩
  exact ha P hP

theorem capacity_nonneg {C : FinitePalette k → Prop} (hC : ∃ P, C P) :
    0 ≤ capacity C := by
  obtain ⟨P, hP⟩ := hC
  exact (Palette.lagrangian_nonneg P.palette).trans (le_capacity hP)

theorem capacity_le_one {C : FinitePalette k → Prop} (hC : ∃ P, C P) :
    capacity C ≤ 1 := capacity_le hC (fun P _ => Palette.lagrangian_le_one P.palette)

end FinitePalette
end SingletonTransfer
