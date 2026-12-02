module

public import SingletonTransfer.Regularity.CellFamilyRegularity

/-!
Actual upper-label fibers may be unused and may have different alphabet
sizes on different constituents. Padding must not add any actual points.
The last check instantiates the bound before all clusters and upper labels.
-/

@[expose] public section

noncomputable section

open SingletonTransfer SingletonTransfer.Regularity
open SingletonTransfer.Regularity.FacePartition
open scoped BigOperators

namespace Phase18CellFamilyChecks

attribute [local instance] Classical.propDecidable

abbrev V (_ : Fin 3) := Fin 2
def alphabet (e : Face 2 (Fin 3)) : ℕ := if 0 ∈ e.val then 2 else 1
def constantLabel (e : Face 2 (Fin 3)) (_ : LocalVertices V e.val) : Fin (alphabet e) :=
  ⟨0, by unfold alphabet; split_ifs <;> decide⟩

-- 1. Label zero is the entire actual assignment set.
example (e : Face 2 (Fin 3)) : paddedLabelCells constantLabel 3 0 e = Finset.univ := by
  ext x
  simp [paddedLabelCells, constantLabel]

-- 2. A valid but unattained label does not produce an artificial cell.
example (e : Face 2 (Fin 3)) : paddedLabelCells constantLabel 3 1 e = ∅ := by
  ext x
  simp [paddedLabelCells, constantLabel]

-- 3. The padded third label is empty regardless of the constituent's
-- actual alphabet size, which can be one or two.
example (e : Face 2 (Fin 3)) : paddedLabelCells constantLabel 3 2 e = ∅ := by
  apply paddedLabelCells_eq_empty constantLabel
  unfold alphabet
  split_ifs <;> decide

-- 4. For at most two actual upper labels, tolerance 1/2 yields summed
-- irregular mass at most one, uniformly before the spaces and label maps.
example (I : Type) [Fintype I] [LinearOrder I] :
    ∃ t : ℕ, 3 ≤ t ∧
      ∀ (W : I → Type) [∀ i, Fintype (W i)] [∀ i, Nonempty (W i)]
        (P : FacePartition 3 I W), (∀ X, P.size X ≤ 3) →
        ∀ (a : Face 3 I → ℕ), (∀ e, a e ≤ 2) →
        ∀ (label : ∀ e : Face 3 I, LocalVertices W e.val → Fin (a e)),
        ∃ Q : FacePartition 3 I W, Q.Refines P ∧
          (∀ X, Q.size X ≤ t) ∧
          (∀ e j, Q.badMass e (labelCell (label e) j) 1 (1 / 2) < 1 / 2) ∧
          ∀ e, (∑ j : Fin (a e), Q.badMass e (labelCell (label e) j) 1 (1 / 2)) ≤ 1 := by
  simpa only [Nat.cast_ofNat, show (2 : ℝ) * (1 / 2) = 1 by norm_num] using
    exists_cell_family_regularity_bound.{0, 0} 3 I 2 3 (fun _ => 1)
    (δ := 1 / 2) (by norm_num)

end Phase18CellFamilyChecks
