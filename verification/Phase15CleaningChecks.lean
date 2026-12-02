module

public import SingletonTransfer.Regularity.CleaningTransversals
public import Mathlib.Tactic.FinCases
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

open SingletonTransfer SingletonTransfer.Regularity.Cleaning
open SingletonTransfer.WeightedKernel
open scoped BigOperators

noncomputable section

namespace Phase15CleaningChecks

def markedPair : Face 2 (Fin 4) := ⟨{0, 1}, by decide⟩
def markedWeight (e : Face 2 (Fin 4)) : ℝ := if e = markedPair then 1 else 0

theorem markedWeight_nonneg (e : Face 2 (Fin 4)) : 0 ≤ markedWeight e := by
  unfold markedWeight
  split_ifs <;> norm_num

example : (∑ e : Face 2 (Fin 4), markedWeight e) = 1 := by
  classical
  simp [markedWeight]

example : (∑ S ∈ (Finset.univ : Finset (Fin 4)).powersetCard 3,
    subsetWeight markedWeight S) = 2 := by
  rw [sum_subsetWeight markedWeight (by decide : 2 ≤ 3)]
  simp [markedWeight]

-- One bad pair on four vertices can be avoided by a genuine three-set.
example : ∃ S : Finset (Fin 4), S.card = 3 ∧ ¬ ({0, 1} : Finset (Fin 4)) ⊆ S := by
  obtain ⟨S, hS, hclean⟩ := exists_subset_all_weights_lt markedWeight markedWeight_nonneg
    (by decide : 2 ≤ 3) (by decide : 3 ≤ Fintype.card (Fin 4))
    (τ := 1) (by norm_num [markedWeight, Nat.choose])
  refine ⟨S, hS, ?_⟩
  intro hpair
  have h := hclean markedPair hpair
  norm_num [markedWeight] at h

-- The nullary face remains present even on an empty vertex type.
example : ∃ S : Finset (Fin 0), S.card = 0 ∧
    ∀ e : Face 0 (Fin 0), e.val ⊆ S → (1 : ℝ) < 2 := by
  apply exists_subset_all_weights_lt (fun _ => 1) (fun _ => by norm_num)
    (by decide : 0 ≤ 0) (by decide : 0 ≤ Fintype.card (Fin 0))
  norm_num [Face.card]

-- Equality in the threshold budget cannot give a strict cleaning conclusion.
example : ¬ ∃ S : Finset (Fin 3), S.card = 2 ∧
    ∀ e : Face 2 (Fin 3), e.val ⊆ S → (1 : ℝ) < 1 := by
  rintro ⟨S, hS, hclean⟩
  exact (lt_irrefl (1 : ℝ)) (hclean ⟨S, hS⟩ (Finset.Subset.refl _))

def pointMass (x : Fin 2) : ℝ := if x = 0 then 1 else 0

theorem pointMass_probability : Palette.IsProbabilityWeight pointMass := by
  constructor
  · intro x
    fin_cases x <;> norm_num [pointMass]
  · norm_num [pointMass, Fin.sum_univ_two]

-- A zero-probability outcome with arbitrarily high bad weights is harmless.
example : ∃ x : Fin 2, 0 < pointMass x ∧ ∃ S : Finset (Fin 4), S.card = 3 ∧
    ∀ e : Face 2 (Fin 4), e.val ⊆ S →
      (if x = 0 then markedWeight e else (100 : ℝ)) < 1 := by
  apply exists_outcome_subset_of_expected_average pointMass_probability
    (fun x e => if x = 0 then markedWeight e else 100)
    (fun x e => by split_ifs <;> first | exact markedWeight_nonneg e | norm_num)
    (by decide : 2 ≤ 3) (by decide : 3 ≤ Fintype.card (Fin 4)) (ε := 1 / 6)
  · norm_num [mean, Fin.sum_univ_two, pointMass, markedWeight, Nat.choose]
  · norm_num

end Phase15CleaningChecks
