module

public import SingletonTransfer.Palette.CoordinateClassCapacity
public import SingletonTransfer.Constructions.RootCoordinateCapacity
public import SingletonTransfer.Theorems.RootClassCapacity

/-!
# The vertex–pair capacity of the full root-deletion class

The exact degree formula passes to the supremum over all finite deficient
data palettes. The upper bound includes empty deleted data parts. For the
reverse bound one isolated data color permits the attained root formula,
and continuity of Phi passes through the unrestricted class supremum.
-/

@[expose] public section

namespace SingletonTransfer.Palette

universe u v w
variable {q : ℕ} {ι : Type u} {W : ι → Type v} {V : Type w}

/-- The structural root representation bounds the degree objective in
terms of any common capacity bound on its deficient deleted data. -/
theorem RootClass.coordinateDegreeCapacity_le_phi [Fintype V] [DecidableEq V]
    {A : ∀ i, Palette 3 (W i)} {P : Palette 3 V}
    (hP : RootClass A q P) (hq : 5 ≤ q) {a : ℝ}
    (hdata : ∀ R : Finset V, Deficient A (P.induce Rᶜ) →
      coordinateDegreeCapacity (P.induce Rᶜ) ≤ a) :
    coordinateDegreeCapacity P ≤ phi q 3 a := by
  obtain ⟨R, _, hD, f, _⟩ := hP.exists_rootExtension_hom
  exact f.coordinateDegreeCapacity_le.trans
    ((coordinateDegreeCapacity_rootExtension_le_phi _ hq).trans
      (phi_mono q 3 (hdata R hD)))

/-- Coordinate-degree capacity of the complete literal root class. -/
noncomputable def rootCoordinateCapacity (A : ∀ i, Palette 3 (W i)) (q : ℕ) : ℝ :=
  FinitePalette.coordinateDegreeCapacity (fun P => RootClass A q P.palette)

theorem coordinateDegreeCapacity_le_rootCoordinateCapacity [Fintype V] [DecidableEq V]
    {A : ∀ i, Palette 3 (W i)} {P : Palette 3 V} (hP : RootClass A q P) :
    coordinateDegreeCapacity P ≤ rootCoordinateCapacity A q := by
  have h := FinitePalette.coordinateDegree_le_capacity
    (C := fun F => RootClass A q F.palette) (P := P.finiteModel) hP.finiteModel
  simpa only [coordinateDegreeCapacity_finiteModel, rootCoordinateCapacity] using h

theorem rootCoordinateCapacity_nonneg (A : ∀ i, Palette 3 (W i)) (q : ℕ)
    (hA : ∀ i, (A i).tuples.Nonempty) : 0 ≤ rootCoordinateCapacity A q :=
  FinitePalette.coordinateDegreeCapacity_nonneg (rootModels_nonempty A q hA)

theorem rootCoordinateCapacity_le_one (A : ∀ i, Palette 3 (W i)) (q : ℕ)
    (hA : ∀ i, (A i).tuples.Nonempty) : rootCoordinateCapacity A q ≤ 1 :=
  FinitePalette.coordinateDegreeCapacity_le_one (rootModels_nonempty A q hA)

theorem rootCoordinateCapacity_le_phi (A : ∀ i, Palette 3 (W i)) (q : ℕ)
    (hq : 5 ≤ q) (hA : ∀ i, (A i).tuples.Nonempty) :
    rootCoordinateCapacity A q ≤ phi q 3 (deficientCoordinateCapacity A) := by
  apply FinitePalette.coordinateDegreeCapacity_le (rootModels_nonempty A q hA)
  intro P hP
  exact hP.coordinateDegreeCapacity_le_phi hq
    (fun _ hD => coordinateDegreeCapacity_le_deficientCoordinateCapacity hD)

/-- Padding by an isolated data color makes the exact attained extension
formula available for every finite deficient palette, including order zero. -/
theorem phi_coordinateDegreeCapacity_le_rootCoordinateCapacity [Fintype V] [DecidableEq V]
    (A : ∀ i, Palette 3 (W i)) (P : Palette 3 V) (q : ℕ)
    (hq : 5 ≤ q) (hA : ∀ i, (A i).tuples.Nonempty)
    (hP : Deficient A P) :
    phi q 3 (coordinateDegreeCapacity P) ≤ rootCoordinateCapacity A q := by
  have hD : Deficient A P.addIsolated :=
    (deficient_addIsolated_iff A P (by decide) hA).mpr hP
  have h := coordinateDegreeCapacity_le_rootCoordinateCapacity (hD.rootExtension q)
  rw [coordinateDegreeCapacity_rootExtension_eq_phi P.addIsolated hq,
    coordinateDegreeCapacity_addIsolated P (by decide)] at h
  exact h

/-- The exact vertex–pair root-capacity identity over the full finite
palette class, with no prescribed bound on the number of data colors. -/
theorem rootCoordinateCapacity_eq_phi (A : ∀ i, Palette 3 (W i)) (q : ℕ)
    (hq : 5 ≤ q) (hA : ∀ i, (A i).tuples.Nonempty) :
    rootCoordinateCapacity A q = phi q 3 (deficientCoordinateCapacity A) := by
  apply le_antisymm (rootCoordinateCapacity_le_phi A q hq hA)
  have hmap := Monotone.map_csSup_of_continuousAt
    (continuous_phi q 3).continuousAt (phi_mono q 3)
    (FinitePalette.coordinateDegreeValues_nonempty (deficientModels_nonempty A hA))
    (FinitePalette.coordinateDegreeValues_bddAbove (fun P => Deficient A P.palette))
  change phi q 3 (sSup (FinitePalette.coordinateDegreeValues
    (fun P => Deficient A P.palette))) ≤ _
  rw [hmap]
  apply csSup_le ((FinitePalette.coordinateDegreeValues_nonempty
    (deficientModels_nonempty A hA)).image _)
  rintro a ⟨b, ⟨P, hP, rfl⟩, rfl⟩
  exact phi_coordinateDegreeCapacity_le_rootCoordinateCapacity A P.palette q hq hA hP

end SingletonTransfer.Palette
