module

public import SingletonTransfer.Palette.CoordinateDegreeCapacity
public import SingletonTransfer.Palette.Clone

/-!
# Coordinate degrees under actual color maps

Independent sampling commutes with pushing the color weights forward,
also when one coordinate has a prescribed color. Every allowed source
tuple remains allowed under a palette homomorphism, so each conditional
degree can only increase. Positive target weight has a positive source
preimage. These facts prove monotonicity of the support-sensitive degree
capacity and its exact invariance under full color cloning.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Palette

open scoped BigOperators
open WeightedKernel

universe u v

variable {k : ℕ} {V : Type u} {W : Type v} [Fintype V] [Fintype W]

attribute [local instance] Classical.propDecidable

/-- Pushing all independent samples forward preserves every finite test
expectation, with arbitrary real weights. -/
theorem sum_prod_pushWeight_mul (f : V → W) (w : V → ℝ)
    (g : (Fin k → W) → ℝ) :
    (∑ t : Fin k → W, (∏ i, pushWeight f w (t i)) * g t) =
      ∑ t : Fin k → V, (∏ i, w (t i)) * g (f ∘ t) := by
  classical
  simp_rw [prod_pushWeight, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  simp only [ite_mul, zero_mul]
  simp

omit [Fintype W] in
/-- A conditional degree is exactly the success probability after
overwriting one coordinate of an independent sample. -/
theorem conditionalDegree_eq_sample_update (P : Palette k V)
    {w : V → ℝ} (hw : IsProbabilityWeight w) (s : Fin k) (x : V) :
    conditionalDegree P w s x =
      ∑ t : Fin k → V, (∏ i, w (t i)) *
        (if Function.update t s x ∈ P.tuples then 1 else 0) := by
  classical
  rw [← fixedSuccess_tuples_eq_conditionalDegree]
  have h := sum_fixedWeight_mul_update hw s x (fun t => if t ∈ P.tuples then 1 else 0)
  simpa [fixedSuccess, mul_ite] using h

/-- Every actual coordinate degree is monotone under a palette
homomorphism after its probability weights are pushed forward. -/
theorem Hom.conditionalDegree_le {P : Palette k V} {Q : Palette k W}
    (f : Hom P Q) {w : V → ℝ} (hw : IsProbabilityWeight w)
    (s : Fin k) (x : V) :
    conditionalDegree P w s x ≤ conditionalDegree Q (pushWeight f w) s (f x) := by
  classical
  rw [conditionalDegree_eq_sample_update P hw,
    conditionalDegree_eq_sample_update Q (hw.pushWeight f), sum_prod_pushWeight_mul]
  apply Finset.sum_le_sum
  intro t _
  have hcomm : f ∘ Function.update t s x = Function.update (f ∘ t) s (f x) := by
    funext i
    by_cases hi : i = s
    · subst i
      simp only [Function.comp_apply, Function.update_self]
    · simp only [Function.comp_apply, Function.update_of_ne hi]
  by_cases ht : Function.update t s x ∈ P.tuples
  · have hmap := f.map_tuple _ ht
    rw [hcomm] at hmap
    simp only [ht, hmap, ↓reduceIte, mul_one, le_refl]
  · simp only [ht, ↓reduceIte, mul_zero]
    exact mul_nonneg (Finset.prod_nonneg (fun i _ => hw.1 (t i)))
      (by split <;> norm_num)

omit [Fintype W] in
/-- A target atom of positive pushed-forward weight has an actual
positive-weight preimage, even when the map is not surjective. -/
theorem exists_positive_preimage_of_pushWeight_pos
    (f : V → W) {w : V → ℝ} (hw : ∀ x, 0 ≤ w x)
    {y : W} (hy : 0 < pushWeight f w y) :
    ∃ x, f x = y ∧ 0 < w x := by
  classical
  obtain ⟨x, hx, hpos⟩ := (Finset.sum_pos_iff_of_nonneg
    (fun x (_ : x ∈ Finset.univ.filter (fun x => f x = y)) => hw x)).mp hy
  exact ⟨x, (Finset.mem_filter.mp hx).2, hpos⟩

/-- The support-sensitive lower bound survives every palette
homomorphism with its true pushed-forward weights. -/
theorem CoordinateDegreeAtLeast.pushWeight {P : Palette k V} {Q : Palette k W}
    (f : Hom P Q) {w : V → ℝ} (hw : IsProbabilityWeight w) {d : ℝ}
    (hd : P.CoordinateDegreeAtLeast w d) :
    Q.CoordinateDegreeAtLeast (pushWeight f w) d := by
  intro s y hy
  obtain ⟨x, rfl, hx⟩ := exists_positive_preimage_of_pushWeight_pos f hw.1 hy
  exact (hd s x hx).trans (f.conditionalDegree_le hw s x)

/-- The coordinate-degree capacity is monotone under genuine palette
homomorphisms. This includes zero-weight colors and noninjective maps. -/
theorem Hom.coordinateDegreeCapacity_le {P : Palette k V} {Q : Palette k W}
    (f : Hom P Q) : coordinateDegreeCapacity P ≤ coordinateDegreeCapacity Q := by
  apply SingletonTransfer.Palette.coordinateDegreeCapacity_le P
    (coordinateDegreeCapacity_nonneg Q)
  intro z hz
  have h := (mem_coordinateDegreeFeasible_iff P z.1 z.2).mp hz
  exact CoordinateDegreeAtLeast.le_capacity Q (h.1.pushWeight f) h.2.1
    (CoordinateDegreeAtLeast.pushWeight f h.1 h.2.2)

theorem coordinateDegreeCapacity_eq_of_homs {P : Palette k V} {Q : Palette k W}
    (f : Hom P Q) (g : Hom Q P) : coordinateDegreeCapacity P = coordinateDegreeCapacity Q :=
  le_antisymm f.coordinateDegreeCapacity_le g.coordinateDegreeCapacity_le

/-- Full clones with at least one copy of every color preserve the
supported minimum coordinate-degree capacity exactly. -/
theorem coordinateDegreeCapacity_clone (P : Palette k V) {f : W → V}
    (hf : Function.Surjective f) :
    coordinateDegreeCapacity (P.clone f) = coordinateDegreeCapacity P :=
  coordinateDegreeCapacity_eq_of_homs (cloneProjection P f) (cloneSection P hf)

end SingletonTransfer.Palette
