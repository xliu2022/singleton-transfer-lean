module

public import SingletonTransfer.Palette.CoordinateDegreeRationalApproximation
public import SingletonTransfer.Palette.CoordinateClassCapacity
public import SingletonTransfer.Weighted.EmpiricalSampling

/-!
# Uniform finite palettes realize the deficient degree supremum

Every supported lower coordinate-degree bound can be approximated by a
palette on a nonempty `Fin m` with its uniform probability weighting.
Projection is an actual homomorphism, so avoidance of every forbidden
palette is preserved. The final cofinality theorem ranges over the full
deficient class and has no prescribed color-order bound.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Palette

open scoped BigOperators
open WeightedKernel

universe u v w
variable {k : ℕ} {V : Type u} {W : Type v} [Fintype V] [Fintype W]

attribute [local instance] Classical.propDecidable

theorem pushWeight_equiv_uniform (e : V ≃ W) :
    pushWeight e (fun _ : V => 1 / (Fintype.card V : ℝ)) =
      fun _ : W => 1 / (Fintype.card W : ℝ) := by
  classical
  funext y
  simp only [pushWeight, Finset.sum_filter, ← e.eq_symm_apply]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [Fintype.card_congr e]

/-- Uniformization keeps a genuine homomorphism back to the original
palette, retaining every allowed lift of each original tuple. -/
theorem exists_uniform_fin_coordinateDegree_approx (P : Palette (k + 1) V)
    {w : V → ℝ} (hw : IsProbabilityWeight w) {d : ℝ}
    (hd : P.CoordinateDegreeAtLeast w d) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, 0 < m ∧ ∃ Q : Palette (k + 1) (Fin m), Nonempty (Hom Q P) ∧
      Q.CoordinateDegreeAtLeast (uniformFinWeight m) (d - ε) := by
  classical
  obtain ⟨n, hn, _, hprob, hdeg⟩ :=
    exists_uniformCountsClone_coordinateDegree_approx P hw hd hε
  let T := P.clone (Sigma.fst : (Σ x, Fin (n x)) → V)
  let e := Fintype.equivFin (Σ x, Fin (n x))
  have hcard : Fintype.card (Σ x, Fin (n x)) = ∑ x, n x := by
    simp only [Fintype.card_sigma, Fintype.card_fin]
  have hpush : pushWeight e (uniformCountsWeight n) =
      uniformFinWeight (Fintype.card (Σ x, Fin (n x))) := by
    have h := pushWeight_equiv_uniform e
    change (pushWeight e (fun _ => 1 / (∑ x, n x : ℕ))) =
      fun _ => 1 / (Fintype.card (Σ x, Fin (n x)) : ℝ)
    simpa only [hcard, Fintype.card_fin] using h
  refine ⟨Fintype.card (Σ x, Fin (n x)), by simpa only [hcard] using hn,
    T.image e, ⟨(cloneProjection P Sigma.fst).comp (imageEquivBack T e)⟩, ?_⟩
  have h := CoordinateDegreeAtLeast.pushWeight (T.toImage e) hprob hdeg
  change (T.image e).CoordinateDegreeAtLeast (pushWeight e (uniformCountsWeight n)) (d - ε) at h
  simpa only [hpush] using h

omit [Fintype W] in
theorem exists_uniform_fin_above_coordinateDegreeCapacity [Nonempty V]
    (P : Palette (k + 1) V) {d : ℝ} (hd : d < coordinateDegreeCapacity P) :
    ∃ m : ℕ, 0 < m ∧ ∃ Q : Palette (k + 1) (Fin m), Nonempty (Hom Q P) ∧
      Q.CoordinateDegreeAtLeast (uniformFinWeight m) d := by
  obtain ⟨w, hw, hdeg⟩ := exists_coordinateDegreeAtLeast_capacity P
  obtain ⟨m, hm, Q, hf, hQ⟩ := exists_uniform_fin_coordinateDegree_approx P hw hdeg
    (sub_pos.mpr hd)
  exact ⟨m, hm, Q, hf, by simpa only [sub_sub_cancel] using hQ⟩

section Deficient

variable {ι : Type v} {U : ι → Type w}

/-- Every strict lower bound on the unrestricted deficient degree
capacity is attained by a uniformly weighted finite deficient palette. -/
theorem exists_uniform_deficient_coordinateDegree_above
    (A : ∀ i, Palette (k + 1) (U i)) (hA : ∀ i, (A i).tuples.Nonempty)
    {d : ℝ} (hd : d < deficientCoordinateCapacity A) :
    ∃ m : ℕ, 0 < m ∧ ∃ Q : Palette (k + 1) (Fin m), Deficient A Q ∧
      Q.CoordinateDegreeAtLeast (uniformFinWeight m) d := by
  obtain ⟨a, ha, hda⟩ := exists_lt_of_lt_csSup
    (FinitePalette.coordinateDegreeValues_nonempty (deficientModels_nonempty A hA)) hd
  obtain ⟨P, hP, rfl⟩ := ha
  have hpad : Deficient A P.palette.addIsolated :=
    (deficient_addIsolated_iff A P.palette (by omega) hA).mpr hP
  have hgap : d < coordinateDegreeCapacity P.palette.addIsolated := by
    simpa only [coordinateDegreeCapacity_addIsolated P.palette (by omega)] using hda
  obtain ⟨m, hm, Q, ⟨f⟩, hdeg⟩ :=
    exists_uniform_fin_above_coordinateDegreeCapacity P.palette.addIsolated hgap
  exact ⟨m, hm, Q, hpad.precomp f, hdeg⟩

/-- A uniform deficient bound is already bounded by the full degree
capacity, so uniform palettes have exactly the same supremum. -/
theorem uniform_deficient_coordinateDegree_le_capacity
    (A : ∀ i, Palette (k + 1) (U i)) {m : ℕ} (hm : 0 < m)
    {Q : Palette (k + 1) (Fin m)} (hQ : Deficient A Q) {d : ℝ}
    (hd : Q.CoordinateDegreeAtLeast (uniformFinWeight m) d) :
    d ≤ deficientCoordinateCapacity A :=
  (CoordinateDegreeAtLeast.le_capacity_of_probabilityWeight Q (by omega)
    (isProbabilityWeight_uniformFinWeight hm) hd).trans
      (coordinateDegreeCapacity_le_deficientCoordinateCapacity hQ)

end Deficient
end SingletonTransfer.Palette
