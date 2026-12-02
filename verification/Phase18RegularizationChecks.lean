module

public import SingletonTransfer.Regularity.CellRegularization

/-!
Kernel checks for actual regular approximation. A two-point profile has
both colours and fails regularity; a separate monochromatic profile is
preserved, and a third profile is empty. Exactly one actual point changes.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open SingletonTransfer SingletonTransfer.Regularity
open SingletonTransfer.Regularity.RegularLabels

namespace Phase18RegularizationChecks

attribute [local instance] Classical.propDecidable

local instance : DecidableEq (Fin 2) := fun x y => Classical.propDecidable (x = y)
local instance : DecidableEq (Fin 3) := fun x y => Classical.propDecidable (x = y)

def profile (x : Fin 3) : Fin 3 := if x = 2 then 1 else 0
def colour (x : Fin 3) : Fin 2 := if x = 0 then 0 else 1
def allTests (_ : Finset (Fin 3)) : Prop := True
def recoloured : Fin 3 → Fin 2 := repair profile colour 0 allTests (1 / 4)

theorem profile_zero : labelCell profile 0 = {0, 1} := by
  ext x
  simp only [mem_labelCell, Finset.mem_insert, Finset.mem_singleton]
  fin_cases x <;> simp [profile, Fin.ext_iff]

theorem profile_one : labelCell profile 1 = {2} := by
  ext x
  simp only [mem_labelCell, Finset.mem_singleton]
  fin_cases x <;> simp [profile, Fin.ext_iff]

theorem profile_two : labelCell profile 2 = ∅ := by
  ext x
  simp only [mem_labelCell, Finset.notMem_empty, iff_false]
  fin_cases x <;> simp [profile, Fin.ext_iff]

theorem colour_zero : labelCell colour 0 = {0} := by
  ext x
  simp only [mem_labelCell, Finset.mem_singleton]
  fin_cases x <;> simp [colour, Fin.ext_iff]

theorem bad_zero : ¬ GoodProfile profile colour allTests (1 / 4) 0 := by
  intro h
  have hc := h (0 : Fin 2)
  rw [colour_zero, profile_zero] at hc
  have ht := hc {0} trivial (by simp) (by norm_num)
  norm_num [relativeDensity, Fin.ext_iff] at ht

theorem good_one : GoodProfile profile colour allTests (1 / 4) 1 := by
  intro c
  apply regularOn_of_constant colour 1
  · intro x hx
    rw [profile_one, Finset.mem_singleton] at hx
    subst x
    norm_num [colour, Fin.ext_iff]
  · norm_num

theorem good_two : GoodProfile profile colour allTests (1 / 4) 2 := by
  intro c
  apply regularOn_of_constant colour 0
  · intro x hx
    rw [profile_two] at hx
    exact (Finset.notMem_empty x hx).elim
  · norm_num

theorem recoloured_values : recoloured 0 = 0 ∧ recoloured 1 = 0 ∧ recoloured 2 = 1 := by
  constructor
  · exact repair_eq_of_bad profile colour 0 allTests (1 / 4) bad_zero
      (by rw [profile_zero]; simp)
  constructor
  · exact repair_eq_of_bad profile colour 0 allTests (1 / 4) bad_zero
      (by rw [profile_zero]; simp)
  · have h := repair_eq_of_good profile colour 0 allTests (1 / 4) good_one
      (x := 2) (by rw [profile_one]; simp)
    simpa [recoloured, colour, Fin.ext_iff] using h

-- 1. A genuinely irregular profile forces an actual change at vertex 1.
example : ¬ GoodProfile profile colour allTests (1 / 4) 0 ∧ recoloured 1 ≠ colour 1 := by
  exact ⟨bad_zero, by rw [recoloured_values.2.1]; norm_num [colour, Fin.ext_iff]⟩

-- 2. Every resulting colour is regular on every profile, at its new density.
example (a : Fin 3) (c : Fin 2) :
    RegularOn (labelCell recoloured c) (labelCell profile a) allTests
      (relativeDensity (labelCell recoloured c) (labelCell profile a)) (1 / 4) :=
  regularOn_repair profile colour 0 allTests (by norm_num) a c

-- 3. The separate original good profile is unchanged.
example : GoodProfile profile colour allTests (1 / 4) 1 ∧ recoloured 2 = colour 2 := by
  exact ⟨good_one, repair_eq_of_good profile colour 0 allTests (1 / 4) good_one
    (by rw [profile_one]; simp)⟩

-- 4. An unused profile is already regular for every original colour.
example : labelCell profile 2 = ∅ ∧ GoodProfile profile colour allTests (1 / 4) 2 :=
  ⟨profile_two, good_two⟩

theorem changed_eq_singleton : changedAssignments profile colour 0 allTests (1 / 4) = {1} := by
  ext x
  simp only [changedAssignments, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton]
  change (recoloured x ≠ colour x) ↔ x = 1
  fin_cases x
  · change (recoloured 0 ≠ colour 0) ↔ (0 : Fin 3) = 1
    rw [recoloured_values.1]
    simp [colour]
  · change (recoloured 1 ≠ colour 1) ↔ (1 : Fin 3) = 1
    rw [recoloured_values.2.1]
    simp [colour]
  · change (recoloured 2 ≠ colour 2) ↔ (2 : Fin 3) = 1
    rw [recoloured_values.2.2]
    simp [colour, Fin.ext_iff]

-- 5. The actual cost is one point, and obeys the general exceptional-count bound.
example : (changedAssignments profile colour 0 allTests (1 / 4)).card = 1 ∧
    (changedAssignments profile colour 0 allTests (1 / 4)).card ≤
      ∑ c : Fin 2, (badAssignments profile colour allTests (1 / 4) c).card := by
  exact ⟨by rw [changed_eq_singleton]; simp,
    card_changedAssignments_le profile colour 0 allTests (1 / 4)⟩

abbrev Vertices (_ : Fin 2) := Fin 2

def upperLabel (e : Face 2 (Fin 2)) (x : LocalVertices Vertices e.val) : Fin 2 :=
  ⟨(∑ i : e.val, (x i).val) % 2, Nat.mod_lt _ (by omega)⟩

-- 6. The actual two-by-two layer admits a common lower refinement and an
-- upper recolouring costing at most two assignments on its constituent.
example (P₀ : FacePartition 2 (Fin 2) Vertices) {t : ℕ}
    (ht : ∀ X, P₀.size X ≤ t) :
    ∃ Q : FacePartition 2 (Fin 2) Vertices,
      ∃ label' : ∀ e : Face 2 (Fin 2), LocalVertices Vertices e.val → Fin 2,
        Q.Refines P₀ ∧
        (∀ e j p, RegularOn (labelCell (label' e) j) (Q.cell e p) (FacePartition.FaceTest 1 e)
          (relativeDensity (labelCell (label' e) j) (Q.cell e p)) (1 / 4)) ∧
        ∀ e, ((Finset.univ.filter fun x => label' e x ≠ upperLabel e x).card : ℝ) ≤ 2 := by
  obtain ⟨Q, label', hQP, _, hreg, hchange⟩ :=
    P₀.exists_bounded_cell_regularization (fun _ => 2) upperLabel (fun _ => 0)
      (c := 2) (fun _ => le_rfl) (fun _ => 1) (δ := 1 / 4) (by norm_num)
      ht 513 (by norm_num [Face.card])
  refine ⟨Q, label', hQP, hreg, ?_⟩
  intro e
  have hc : Fintype.card (LocalVertices Vertices e.val) = 4 := by
    simp [LocalVertices, Vertices, Fintype.card_pi, e.property]
  have h := hchange e
  norm_num [hc] at h
  exact_mod_cast h

end Phase18RegularizationChecks
