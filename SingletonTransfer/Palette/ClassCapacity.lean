module

public import SingletonTransfer.Palette.FiniteModel
public import SingletonTransfer.Palette.Forbidden

/-!
# Capacities of the deficient classes

Capacities range over all finite orders. Relabeling to `Fin n` preserves both
homomorphism-freeness and the Lagrangian. Adding one isolated data color makes
the data type nonempty without changing its value or forbidden-family status.
-/

@[expose] public section

namespace SingletonTransfer.Palette

universe u v w
variable {k : ℕ} {ι : Type u} {W : ι → Type v} {V : Type w}

theorem Deficient.finiteModel [Fintype V] {A : ∀ i, Palette k (W i)}
    {P : Palette k V} (hP : Deficient A P) : Deficient A P.finiteModel.palette :=
  (deficient_image_equiv A P (Fintype.equivFin V)).mpr hP

theorem Rainbow.addIsolated {P : Palette k V} (hP : P.Rainbow) : P.addIsolated.Rainbow := by
  classical
  exact hP.image Sum.inl_injective

theorem Symmetric.addIsolated {P : Palette k V} (hP : P.Symmetric) :
    P.addIsolated.Symmetric := by
  classical
  exact hP.image Sum.inl

/-- An isolated data color does not change the Lagrangian at positive arity. -/
theorem lagrangian_addIsolated [Fintype V] (P : Palette k V) (hk : 0 < k) :
    lagrangian P.addIsolated = lagrangian P := by
  classical
  cases isEmpty_or_nonempty V with
  | inl hv =>
    let : IsEmpty V := hv
    have hp : P.addIsolated = empty k (V ⊕ Unit) := by
      have he : P.addIsolated.tuples = ∅ := by
        simp [addIsolated, image, tuples_eq_empty_of_isEmpty P hk]
      exact congrArg Palette.mk he
    simp [hp]
  | inr hv =>
    let : Nonempty V := hv
    exact lagrangian_eq_of_homs (foldIsolatedHom P (Classical.choice hv)) (addIsolatedHom P)

/-- Capacity over all finite deficient palettes. -/
noncomputable def deficientCapacity (A : ∀ i, Palette k (W i)) : ℝ :=
  FinitePalette.capacity (fun P => Deficient A P.palette)

/-- Capacity over finite symmetric rainbow deficient palettes. -/
noncomputable def ordinaryDeficientCapacity (A : ∀ i, Palette k (W i)) : ℝ :=
  FinitePalette.capacity (fun P => Deficient A P.palette ∧ P.palette.Rainbow ∧ P.palette.Symmetric)

theorem deficientModels_nonempty (A : ∀ i, Palette k (W i))
    (hA : ∀ i, (A i).tuples.Nonempty) : ∃ P : FinitePalette k, Deficient A P.palette :=
  ⟨⟨1, empty k (Fin 1)⟩, deficient_empty A hA⟩

theorem ordinaryDeficientModels_nonempty (A : ∀ i, Palette k (W i))
    (hA : ∀ i, (A i).tuples.Nonempty) :
    ∃ P : FinitePalette k, Deficient A P.palette ∧ P.palette.Rainbow ∧ P.palette.Symmetric :=
  ⟨⟨1, empty k (Fin 1)⟩, deficient_empty A hA, rainbow_empty, symmetric_empty⟩

theorem lagrangian_le_deficientCapacity [Fintype V] {A : ∀ i, Palette k (W i)}
    {P : Palette k V} (hP : Deficient A P) : lagrangian P ≤ deficientCapacity A := by
  have h := FinitePalette.le_capacity
    (C := fun F => Deficient A F.palette) (P := P.finiteModel) hP.finiteModel
  simpa only [lagrangian_finiteModel, deficientCapacity] using h

theorem lagrangian_le_ordinaryDeficientCapacity [Fintype V]
    {A : ∀ i, Palette k (W i)} {P : Palette k V}
    (hP : Deficient A P) (hR : P.Rainbow) (hS : P.Symmetric) :
    lagrangian P ≤ ordinaryDeficientCapacity A := by
  have h := FinitePalette.le_capacity
    (C := fun F => Deficient A F.palette ∧ F.palette.Rainbow ∧ F.palette.Symmetric)
    (P := P.finiteModel)
    ⟨hP.finiteModel, hR.finiteModel, hS.finiteModel⟩
  simpa only [lagrangian_finiteModel, ordinaryDeficientCapacity] using h

theorem deficientCapacity_nonneg (A : ∀ i, Palette k (W i))
    (hA : ∀ i, (A i).tuples.Nonempty) : 0 ≤ deficientCapacity A :=
  FinitePalette.capacity_nonneg (deficientModels_nonempty A hA)

theorem deficientCapacity_le_one (A : ∀ i, Palette k (W i))
    (hA : ∀ i, (A i).tuples.Nonempty) : deficientCapacity A ≤ 1 :=
  FinitePalette.capacity_le_one (deficientModels_nonempty A hA)

theorem ordinaryDeficientCapacity_nonneg (A : ∀ i, Palette k (W i))
    (hA : ∀ i, (A i).tuples.Nonempty) : 0 ≤ ordinaryDeficientCapacity A :=
  FinitePalette.capacity_nonneg (ordinaryDeficientModels_nonempty A hA)

theorem ordinaryDeficientCapacity_le_one (A : ∀ i, Palette k (W i))
    (hA : ∀ i, (A i).tuples.Nonempty) : ordinaryDeficientCapacity A ≤ 1 :=
  FinitePalette.capacity_le_one (ordinaryDeficientModels_nonempty A hA)

end SingletonTransfer.Palette
