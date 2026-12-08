module

public import SingletonTransfer.Structure.InducedProfileMeasure

/-! # The induced probability laws recover every original profile moment -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.InducedProfile

open MeasureTheory
attribute [local instance] Classical.propDecidable

universe u
variable {k : ℕ} {V : Type u} [Fintype V] [DecidableEq V]

theorem expectation_contains {p : HomProfile k} (hp : p ∈ limitProfiles k)
    (S : Finset (Edge k V)) :
    expectation p (fun A => if S ⊆ A then (1 : ℝ) else 0) =
      (p (finiteTestOf (graph S)) : ℝ) := by
  have hc : IsClosed {p : HomProfile k |
      expectation p (fun A => if S ⊆ A then (1 : ℝ) else 0) =
        (p (finiteTestOf (graph S)) : ℝ)} :=
    isClosed_eq (continuous_expectation _) (continuous_profile_coordinate _)
  apply closure_minimal (t := {p : HomProfile k |
    expectation p (fun A => if S ⊆ A then (1 : ℝ) else 0) =
      (p (finiteTestOf (graph S)) : ℝ)}) ?_ hc hp
  rintro p ⟨N, hN, G, rfl⟩
  change expectation (finiteHomProfile G hN) (fun A => if S ⊆ A then (1 : ℝ) else 0) =
    finiteHomDensity (finiteTestOf (graph S)) G
  rw [expectation_finite]
  exact (moment_finite G hN S).symm

theorem law_all_edges (p : HomProfile k) (hp : p ∈ limitProfiles k) (A : KGraph k V) :
    law p hp (fun S : Finset (Edge k V) => decide (coordinates A ⊆ S)) {true} =
      ENNReal.ofReal (p (finiteTestOf A)) := by
  have hh := law_apply p hp
    (fun S : Finset (Edge k V) => decide (coordinates A ⊆ S))
    ({true} : Set Bool) (measurableSet_singleton true)
  simp only [Set.mem_singleton_iff, decide_eq_true_eq] at hh
  rw [expectation_contains hp, graph_coordinates] at hh
  exact hh

end SingletonTransfer.Structure.InducedProfile
