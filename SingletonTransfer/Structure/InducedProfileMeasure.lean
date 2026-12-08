module

public import SingletonTransfer.Structure.InducedProfileRestriction

/-! # The induced profile polynomials define actual probability measures -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.InducedProfile

open MeasureTheory KGraph Palette WeightedKernel
open scoped BigOperators ENNReal
attribute [local instance] Classical.propDecidable

universe u v w
variable {k : ℕ} {U : Type u} {V : Type v} {Y : Type w}
  [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]

omit [Fintype U] [DecidableEq U] in
def distribution (p : HomProfile k) (hp : p ∈ limitProfiles k) : PMF (Finset (Edge k V)) :=
  PMF.ofFintype (fun A => ENNReal.ofReal (mass p A)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun A _ => mass_nonneg hp A), sum_mass hp,
      ENNReal.ofReal_one])

omit [Fintype U] [DecidableEq U] in
@[simp] theorem distribution_apply (p : HomProfile k) (hp : p ∈ limitProfiles k)
    (A : Finset (Edge k V)) : distribution p hp A = ENNReal.ofReal (mass p A) := rfl

variable [MeasurableSpace Y]

omit [Fintype U] [DecidableEq U] in
/-- Read any prescribed observable of the complete sampled finite graph. -/
def law (p : HomProfile k) (hp : p ∈ limitProfiles k)
    (F : Finset (Edge k V) → Y) : Measure Y :=
  ((distribution p hp).map F).toMeasure

omit [Fintype U] [DecidableEq U] in
instance law_probability (p : HomProfile k) (hp : p ∈ limitProfiles k)
    (F : Finset (Edge k V) → Y) : IsProbabilityMeasure (law p hp F) := by
  unfold law
  infer_instance

omit [Fintype U] [DecidableEq U] in
theorem law_apply (p : HomProfile k) (hp : p ∈ limitProfiles k)
    (F : Finset (Edge k V) → Y) (S : Set Y) (hS : MeasurableSet S) :
    law p hp F S = ENNReal.ofReal
      (expectation p (fun A => if F A ∈ S then (1 : ℝ) else 0)) := by
  rw [law, PMF.toMeasure_apply_eq_toOuterMeasure_apply _ hS,
    PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply_fintype]
  unfold expectation mean
  rw [ENNReal.ofReal_sum_of_nonneg (fun A _ => mul_nonneg (mass_nonneg hp A)
    (by split_ifs <;> norm_num))]
  apply Finset.sum_congr rfl
  intro A _
  by_cases h : F A ∈ S
  · have hi : A ∈ F ⁻¹' S := h
    rw [Set.indicator_of_mem hi, distribution_apply, ite_eq_left h, mul_one]
  · have hi : A ∉ F ⁻¹' S := h
    rw [Set.indicator_of_notMem hi, ite_eq_right h, mul_zero, ENNReal.ofReal_zero]

theorem law_restrict (p : HomProfile k) (hp : p ∈ limitProfiles k)
    (f : U ↪ V) (F : Finset (Edge k U) → Y) :
    law p hp (fun A => F (restrict f A)) = law p hp F := by
  apply Measure.ext
  intro S hS
  rw [law_apply _ _ _ _ hS, law_apply _ _ _ _ hS]
  congr 1
  exact expectation_restrict hp f (fun A => if F A ∈ S then (1 : ℝ) else 0)

omit [Fintype U] [DecidableEq U] in
theorem law_map {Z : Type*} [MeasurableSpace Z]
    (p : HomProfile k) (hp : p ∈ limitProfiles k)
    (F : Finset (Edge k V) → Y) (g : Y → Z) (hg : Measurable g) :
    (law p hp F).map g = law p hp (g ∘ F) := by
  apply Measure.ext
  intro S hS
  rw [Measure.map_apply hg hS, law_apply _ _ _ _ (hg hS), law_apply _ _ _ _ hS]
  rfl

end SingletonTransfer.Structure.InducedProfile
