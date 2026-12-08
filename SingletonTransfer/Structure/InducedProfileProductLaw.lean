module

public import SingletonTransfer.Structure.InducedProfileMeasure
public import SingletonTransfer.Structure.InducedProfileDissociation
public import Mathlib.Probability.Independence.Basic

/-! # Product identities for genuine induced graph laws on disjoint vertices -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.InducedProfile

open MeasureTheory ProbabilityTheory KGraph Palette WeightedKernel
open scoped ENNReal

universe u v w y z
variable {k : ℕ} {U : Type u} {V : Type v} {Z : Type w}
  [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
  [Fintype Z] [DecidableEq Z]
  {Y₁ : Type y} {Y₂ : Type z} [MeasurableSpace Y₁] [MeasurableSpace Y₂]

/-- Independence of the full induced observations is an equality of actual
probability measures, with arbitrary measurable observation spaces. -/
theorem law_prod_of_disjoint (p : HomProfile k) (hp : p ∈ limitProfiles k)
    (f : U ↪ Z) (g : V ↪ Z) (hdisj : ∀ u v, f u ≠ g v)
    (F : Finset (Edge k U) → Y₁) (G : Finset (Edge k V) → Y₂) :
    law p hp (fun A => (F (restrict f A), G (restrict g A))) =
      (law p hp F).prod (law p hp G) := by
  classical
  apply Measure.ext_prod
  intro S T hS hT
  rw [law_apply p hp _ _ (hS.prod hT), Measure.prod_prod,
    law_apply p hp F S hS, law_apply p hp G T hT]
  have hF : 0 ≤ expectation p (fun A => if F A ∈ S then (1 : ℝ) else 0) :=
    mean_nonneg (mass_probability hp).1 (fun A => by split_ifs <;> norm_num)
  rw [← ENNReal.ofReal_mul hF]
  congr 1
  convert expectation_disjoint hp f g hdisj
    (fun A => if F A ∈ S then (1 : ℝ) else 0)
    (fun A => if G A ∈ T then (1 : ℝ) else 0) using 1
  unfold expectation mean
  apply Finset.sum_congr rfl
  intro A _
  congr 1
  by_cases hs : F (restrict f A) ∈ S <;>
    by_cases ht : G (restrict g A) ∈ T <;> simp [hs, ht]

end SingletonTransfer.Structure.InducedProfile
