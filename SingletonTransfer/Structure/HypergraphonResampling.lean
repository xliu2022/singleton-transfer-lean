module

public import SingletonTransfer.Structure.SamplingCoordinates
public import SingletonTransfer.Structure.HypergraphonKernelFubini

/-! # Replacing one finite product coordinate by a fresh independent copy -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.Hypergraphon

open MeasureTheory Function Set
open scoped BigOperators unitInterval

universe u v

/-- Adjoin one independent coordinate, indexed by `none`. -/
def freshCoordinates {J : Type u} {Y : Type v} (p : (J → Y) × Y) : Option J → Y :=
  fun j => j.elim p.2 p.1

@[fun_prop]
theorem measurable_freshCoordinates {J : Type u} {Y : Type v} [MeasurableSpace Y] :
    Measurable (freshCoordinates (J := J) (Y := Y)) := by
  apply Measurable.of_eval
  intro j
  cases j with
  | none => exact measurable_snd
  | some j => exact (measurable_pi_apply j).comp measurable_fst

theorem measurePreserving_freshCoordinates {J : Type u} [Fintype J] {Y : Type v}
    [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν] :
    MeasurePreserving (freshCoordinates (J := J) (Y := Y))
      ((Measure.pi (fun _ : J => ν)).prod ν) (Measure.pi (fun _ : Option J => ν)) := by
  classical
  refine ⟨measurable_freshCoordinates, ?_⟩
  symm
  apply Measure.pi_eq
  intro s hs
  have hrect : MeasurableSet (Set.pi Set.univ s) :=
    MeasurableSet.pi (Set.to_countable _) (fun i _ => hs i)
  rw [Measure.map_apply measurable_freshCoordinates hrect]
  have hpre : freshCoordinates ⁻¹' Set.pi Set.univ s =
      (Set.pi Set.univ (fun j : J => s (some j))) ×ˢ s none := by
    ext p
    simp [freshCoordinates, Set.mem_pi, Option.forall, and_comm]
  rw [hpre, Measure.prod_prod, Measure.pi_pi]
  simp [Fintype.prod_option, mul_comm]

/-- Select the new coordinate at one label and retain all the other old coordinates. -/
def updateCoordinateEmbedding {J : Type u} [DecidableEq J] (i : J) : J ↪ Option J where
  toFun j := if j = i then none else some j
  inj' := by
    intro a b hab
    by_cases ha : a = i <;> by_cases hb : b = i <;> simp_all

/-- Independently resampling a single coordinate preserves the finite product law. -/
theorem measurePreserving_updateCoordinate {J : Type u} [Fintype J] [DecidableEq J]
    {Y : Type v} [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν] (i : J) :
    MeasurePreserving (fun p : (J → Y) × Y => Function.update p.1 i p.2)
      ((Measure.pi (fun _ : J => ν)).prod ν) (Measure.pi (fun _ : J => ν)) := by
  have hm := (Sampling.measurePreserving_coordinateRestriction (fun _ : Option J => ν)
    (updateCoordinateEmbedding i)).comp (measurePreserving_freshCoordinates ν)
  convert hm using 1
  funext p j
  change Function.update p.1 i p.2 j = (if j = i then none else some j).elim p.2 p.1
  by_cases hj : j = i <;> simp [hj]

/-- The face corresponding to the first pair, available for uniformity at least three. -/
def firstPairFace (n : ℕ) : AuxFace (n+3) (Fin (n+3)) :=
  ⟨{0, 1}, by have h01 : (0 : Fin (n+3)) ≠ 1 := Fin.zero_ne_one; simp [h01]⟩

/-- Fix the shared pair coordinate, leaving all other completion coordinates present. -/
def overwritePairCoordinate {n : ℕ} {Ω : Type u} (u : I) (z : PairCompletion (n+1) Ω) :
    PairCompletion (n+1) Ω :=
  (z.1, Function.update z.2 (firstPairFace n) u)

@[fun_prop]
theorem measurable_overwritePairCoordinate {n : ℕ} {Ω : Type u} [MeasurableSpace Ω] :
    Measurable (fun p : I × PairCompletion (n+1) Ω => overwritePairCoordinate p.1 p.2) := by
  unfold overwritePairCoordinate
  fun_prop

/-- Drawing a new uniform pair coordinate before completing the edge reproduces exactly
the original completion law. -/
theorem measurePreserving_overwritePairCoordinate {n : ℕ} {Ω : Type u} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] :
    MeasurePreserving (fun p : I × PairCompletion (n+1) Ω => overwritePairCoordinate p.1 p.2)
      ((volume : Measure I).prod (pairCompletionMeasure μ)) (pairCompletionMeasure μ) := by
  have ha := measurePreserving_prodAssoc (Measure.pi (fun _ : Fin (n+1) => μ))
    (Measure.pi (fun _ : AuxFace (n+3) (Fin (n+3)) => (volume : Measure I))) (volume : Measure I)
  exact ((MeasurePreserving.id (Measure.pi (fun _ : Fin (n+1) => μ))).prod
    (measurePreserving_updateCoordinate (volume : Measure I) (firstPairFace n))).comp
      (ha.comp Measure.measurePreserving_swap)

end SingletonTransfer.Structure.Hypergraphon
