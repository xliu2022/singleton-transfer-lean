module

public import SingletonTransfer.Palette.CoordinateDegreeWeights
public import SingletonTransfer.Palette.ClassCapacity

/-!
# Coordinate-degree capacities over all finite palettes

The supremum ranges over every finite order. Relabelling and adjoining an
isolated color preserve the supported-coordinate degree capacity. These
facts let the deficient-class objective include palettes with an empty
color type without imposing an artificial nonemptiness restriction.
-/

@[expose] public section

namespace SingletonTransfer

namespace Palette

universe u v
variable {k : ℕ} {V : Type u} {W : Type v} [Fintype V] [Fintype W]

theorem coordinateDegreeCapacity_image_equiv [DecidableEq W] (P : Palette k V) (e : V ≃ W) :
    coordinateDegreeCapacity (P.image e) = coordinateDegreeCapacity P :=
  coordinateDegreeCapacity_eq_of_homs (imageEquivBack P e) (P.toImage e)

@[simp] theorem coordinateDegreeCapacity_finiteModel (P : Palette k V) :
    coordinateDegreeCapacity P.finiteModel.palette = coordinateDegreeCapacity P :=
  coordinateDegreeCapacity_image_equiv P (Fintype.equivFin V)

theorem coordinateDegreeCapacity_addIsolated (P : Palette k V) (hk : 0 < k) :
    coordinateDegreeCapacity P.addIsolated = coordinateDegreeCapacity P := by
  classical
  cases isEmpty_or_nonempty V with
  | inl hv =>
    let : IsEmpty V := hv
    have hp : P.addIsolated = empty k (V ⊕ Unit) := by
      have he : P.addIsolated.tuples = ∅ := by
        simp [addIsolated, image, tuples_eq_empty_of_isEmpty P hk]
      exact congrArg Palette.mk he
    simp only [hp, coordinateDegreeCapacity_empty hk, coordinateDegreeCapacity_of_isEmpty P hk]
  | inr hv =>
    let : Nonempty V := hv
    exact coordinateDegreeCapacity_eq_of_homs
      (foldIsolatedHom P (Classical.choice hv)) (addIsolatedHom P)

end Palette

namespace FinitePalette

variable {k : ℕ}

/-- All supported-coordinate degree capacities in the given finite class. -/
def coordinateDegreeValues (C : FinitePalette k → Prop) : Set ℝ :=
  {a | ∃ P, C P ∧ Palette.coordinateDegreeCapacity P.palette = a}

/-- The class supremum imposes no bound on the number of colors. -/
noncomputable def coordinateDegreeCapacity (C : FinitePalette k → Prop) : ℝ :=
  sSup (coordinateDegreeValues C)

theorem coordinateDegreeValues_bddAbove (C : FinitePalette k → Prop) :
    BddAbove (coordinateDegreeValues C) := by
  refine ⟨1, ?_⟩
  rintro a ⟨P, _, rfl⟩
  exact Palette.coordinateDegreeCapacity_le_one _

theorem coordinateDegreeValues_nonempty {C : FinitePalette k → Prop} (hC : ∃ P, C P) :
    (coordinateDegreeValues C).Nonempty := by
  obtain ⟨P, hP⟩ := hC
  exact ⟨_, P, hP, rfl⟩

theorem coordinateDegree_le_capacity {C : FinitePalette k → Prop}
    {P : FinitePalette k} (hP : C P) :
    Palette.coordinateDegreeCapacity P.palette ≤ coordinateDegreeCapacity C :=
  le_csSup (coordinateDegreeValues_bddAbove C) ⟨P, hP, rfl⟩

theorem coordinateDegreeCapacity_le {C : FinitePalette k → Prop}
    (hC : ∃ P, C P) {a : ℝ}
    (ha : ∀ P, C P → Palette.coordinateDegreeCapacity P.palette ≤ a) :
    coordinateDegreeCapacity C ≤ a := by
  apply csSup_le (coordinateDegreeValues_nonempty hC)
  rintro b ⟨P, hP, rfl⟩
  exact ha P hP

theorem coordinateDegreeCapacity_nonneg {C : FinitePalette k → Prop} (hC : ∃ P, C P) :
    0 ≤ coordinateDegreeCapacity C := by
  obtain ⟨P, hP⟩ := hC
  exact (Palette.coordinateDegreeCapacity_nonneg P.palette).trans
    (coordinateDegree_le_capacity hP)

theorem coordinateDegreeCapacity_le_one {C : FinitePalette k → Prop} (hC : ∃ P, C P) :
    coordinateDegreeCapacity C ≤ 1 :=
  coordinateDegreeCapacity_le hC (fun P _ => Palette.coordinateDegreeCapacity_le_one P.palette)

theorem coordinateDegreeCapacity_le_capacity {C : FinitePalette k → Prop}
    (hC : ∃ P, C P) (hk : 0 < k) : coordinateDegreeCapacity C ≤ capacity C :=
  coordinateDegreeCapacity_le hC (fun P hP =>
    (Palette.coordinateDegreeCapacity_le_lagrangian P.palette hk).trans (le_capacity hP))

end FinitePalette

namespace Palette

universe u v w
variable {k : ℕ} {ι : Type u} {W : ι → Type v} {V : Type w}

/-- The vertex–pair palette objective over all finite deficient palettes. -/
noncomputable def deficientCoordinateCapacity (A : ∀ i, Palette k (W i)) : ℝ :=
  FinitePalette.coordinateDegreeCapacity (fun P => Deficient A P.palette)

theorem coordinateDegreeCapacity_le_deficientCoordinateCapacity [Fintype V]
    {A : ∀ i, Palette k (W i)} {P : Palette k V} (hP : Deficient A P) :
    coordinateDegreeCapacity P ≤ deficientCoordinateCapacity A := by
  have h := FinitePalette.coordinateDegree_le_capacity
    (C := fun F => Deficient A F.palette) (P := P.finiteModel) hP.finiteModel
  simpa only [coordinateDegreeCapacity_finiteModel, deficientCoordinateCapacity] using h

theorem deficientCoordinateCapacity_nonneg (A : ∀ i, Palette k (W i))
    (hA : ∀ i, (A i).tuples.Nonempty) : 0 ≤ deficientCoordinateCapacity A :=
  FinitePalette.coordinateDegreeCapacity_nonneg (deficientModels_nonempty A hA)

theorem deficientCoordinateCapacity_le_one (A : ∀ i, Palette k (W i))
    (hA : ∀ i, (A i).tuples.Nonempty) : deficientCoordinateCapacity A ≤ 1 :=
  FinitePalette.coordinateDegreeCapacity_le_one (deficientModels_nonempty A hA)

theorem deficientCoordinateCapacity_le_deficientCapacity (A : ∀ i, Palette k (W i))
    (hA : ∀ i, (A i).tuples.Nonempty) (hk : 0 < k) :
    deficientCoordinateCapacity A ≤ deficientCapacity A :=
  FinitePalette.coordinateDegreeCapacity_le_capacity (deficientModels_nonempty A hA) hk

end Palette
end SingletonTransfer
