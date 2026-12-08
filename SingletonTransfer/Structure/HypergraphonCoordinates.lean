module

public import SingletonTransfer.Structure.Hypergraphon

/-! # Coordinate relabellings and invariance of the product sampling law -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.Hypergraphon

open MeasureTheory
open scoped unitInterval

universe u v w

/-- The proper faces are relabelled by the same vertex equivalence. -/
def auxEquiv {k : ℕ} {U : Type u} {V : Type v} (e : U ≃ V) : AuxFace k U ≃ AuxFace k V where
  toFun := mapAuxFace e.toEmbedding
  invFun := mapAuxFace e.symm.toEmbedding
  left_inv := by
    intro s
    apply Subtype.ext
    simp [mapAuxFace, Finset.map_map]
  right_inv := by
    intro s
    apply Subtype.ext
    simp [mapAuxFace, Finset.map_map]

/-- Coordinate restriction along a bijection is a measurable equivalence. -/
def coordinatesEquiv {k : ℕ} {U : Type u} {V : Type v} {Ω : Type w}
    [MeasurableSpace Ω] (e : U ≃ V) : Coordinates k V Ω ≃ᵐ Coordinates k U Ω :=
  (MeasurableEquiv.piCongrLeft (fun _ : U => Ω) e.symm).prodCongr
    (MeasurableEquiv.piCongrLeft (fun _ : AuxFace k U => I) (auxEquiv e).symm)

theorem coordinatesEquiv_apply {k : ℕ} {U : Type u} {V : Type v} {Ω : Type w}
    [MeasurableSpace Ω] (e : U ≃ V) (x : Coordinates k V Ω) :
    coordinatesEquiv e x = restrict e.toEmbedding x := by
  apply Prod.ext
  · funext i
    change (Equiv.piCongrLeft (fun _ : U => Ω) e.symm) x.1 i = x.1 (e i)
    rw [Equiv.piCongrLeft_apply_eq_cast]
    rfl
  · funext s
    change (Equiv.piCongrLeft (fun _ : AuxFace k U => I) (auxEquiv e).symm) x.2 s =
      x.2 (mapAuxFace e.toEmbedding s)
    rw [Equiv.piCongrLeft_apply_eq_cast]
    rfl

/-- Relabelling all vertices and all their faces preserves the actual sampling law. -/
theorem measurePreserving_coordinatesEquiv {k : ℕ} {U : Type u} {V : Type v} {Ω : Type w}
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] [MeasurableSpace Ω]
    (e : U ≃ V) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    MeasurePreserving (coordinatesEquiv (k := k) (Ω := Ω) e)
      (coordinateMeasure μ) (coordinateMeasure μ) := by
  exact (measurePreserving_piCongrLeft (fun _ : U => μ) e.symm).prod
    (measurePreserving_piCongrLeft (fun _ : AuxFace k U => (volume : Measure I)) (auxEquiv e).symm)

/-- Integral invariance includes all higher-face coordinates. -/
theorem integral_restrict_equiv {k : ℕ} {U : Type u} {V : Type v} {Ω : Type w}
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] [MeasurableSpace Ω]
    (e : U ≃ V) (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Coordinates k U Ω → ℝ) :
    (∫ x, f (restrict e.toEmbedding x) ∂coordinateMeasure μ) =
      ∫ x, f x ∂coordinateMeasure μ := by
  simpa only [coordinatesEquiv_apply] using
    (measurePreserving_coordinatesEquiv e μ).integral_comp' f

end SingletonTransfer.Structure.Hypergraphon
