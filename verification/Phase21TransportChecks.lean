module

public import SingletonTransfer.Regularity.ActualCellTransport
public import SingletonTransfer.Regularity.AmplificationParameters

/-!
Kernel checks for actual-cell transport, including unused labels, empty
spaces, zero thresholds, and the order of the amplification parameters.
-/

@[expose] public section

noncomputable section

open SingletonTransfer SingletonTransfer.Regularity

namespace Phase21TransportChecks

private def unusedLabel (x : Bool) : Fin 3 := if x then 0 else 2

private theorem sameCells (x y : Bool) :
    unusedLabel x = unusedLabel y ↔ (!x) = (!y) := by
  cases x <;> cases y <;> norm_num [unusedLabel]

-- Empty label 1 does not affect any actual cell or exceptional assignment.
example : labelCell unusedLabel (unusedLabel true) = labelCell not false := by
  simpa only [Bool.not_true] using labelCell_eq_of_same_fibers sameCells true

example (E : Finset Bool) (test : Finset Bool → Prop) (δ : ℝ) :
    irregularAssignments unusedLabel E test δ =
      irregularAssignments not E test δ :=
  irregularAssignments_eq_of_same_fibers sameCells E test δ

-- The coarse and fine label sets can be changed independently.
example (E : Finset Bool) (η : ℝ) :
    densityChangeAssignments (fun _ : Bool => (0 : Fin 2)) unusedLabel E η =
      densityChangeAssignments (fun _ : Bool => ()) not E η := by
  exact densityChangeAssignments_eq_of_same_fibers (by intros; simp) sameCells E η

-- An empty assignment space has no exceptional points.
example (p : Fin 0 → Bool) (E : Finset (Fin 0)) (test : Finset (Fin 0) → Prop)
    (δ : ℝ) : irregularAssignments p E test δ = ∅ := by
  ext x
  exact Fin.elim0 x

-- A zero density-change threshold includes points where both densities agree.
example {X : Type} [Fintype X] [DecidableEq X] {A : Type}
    (p : X → A) (E : Finset X) :
    densityChangeAssignments p p E 0 = Finset.univ := by
  ext x
  simp only [mem_densityChangeAssignments, sub_self, abs_zero, le_refl, Finset.mem_univ]

-- Every positive threshold excludes such unchanged points.
example {X : Type} [Fintype X] [DecidableEq X] {A : Type}
    (p : X → A) (E : Finset X) {η : ℝ} (hη : 0 < η) :
    densityChangeAssignments p p E η = ∅ := by
  ext x
  simp only [mem_densityChangeAssignments, sub_self, abs_zero, Finset.notMem_empty,
    iff_false, not_le]
  exact hη

-- With a small lower density, a larger finite test count supplies the budget.
example : (1 / 10 : ℝ) ^ 2 / 4 / 51 + (51 - 1) * (1 / 1000) ^ 2 ≤
    (1 / 10) * (1 / 1000) := by norm_num

-- The top tolerance is selected before every possible positive lower density.
example : ∃ δ : ℝ, 0 < δ ∧ ∀ μ : ℝ, 0 < μ →
    ∃ q : ℕ, 0 < q ∧ δ / (q : ℝ) + ((q : ℝ) - 1) * μ ^ 2 ≤ (1 / 100) * μ :=
  exists_top_tolerance_for_union_amplification (by norm_num)

end Phase21TransportChecks
