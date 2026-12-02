module

public import SingletonTransfer.Regularity.EnergyPartition

/-!
Kernel checks of the actual real-valued finite conditional averages.
The two-point computations cover a strict energy increase and zero-weight
cells, including an unused label. The last checks retain the quantifier
over initial partitions after the iteration bound has been chosen.
-/

@[expose] public section

noncomputable section

open SingletonTransfer SingletonTransfer.Regularity SingletonTransfer.WeightedKernel
open scoped BigOperators

namespace Phase14EnergyChecks

def uniformTwo (_ : Fin 2) : ℝ := 1 / 2
def firstPoint : Finset (Fin 2) := {0}
def firstIndicator : Fin 2 → ℝ := indicator firstPoint
def oneCell (_ : Fin 2) : Fin 1 := 0

theorem uniformTwo_probability : Palette.IsProbabilityWeight uniformTwo := by
  constructor
  · intro x
    norm_num [uniformTwo]
  · norm_num [uniformTwo, Fin.sum_univ_two]

theorem firstIndicator_mem_Icc (x : Fin 2) : firstIndicator x ∈ Set.Icc (0 : ℝ) 1 := by
  fin_cases x <;> norm_num [firstIndicator, firstPoint, indicator]

theorem oneCell_average (x : Fin 2) :
    conditionalAverage uniformTwo oneCell firstIndicator x = 1 / 2 := by
  norm_num [conditionalAverage, cellAverage, cellTotal, cellMass, Palette.pushWeight,
    Finset.sum_filter, Fin.sum_univ_two, uniformTwo, oneCell, firstIndicator,
    firstPoint, indicator]

theorem split_average (x : Fin 2) :
    conditionalAverage uniformTwo (splitBySet oneCell firstPoint) firstIndicator x =
      firstIndicator x := by
  simp only [conditionalAverage, cellAverage, cellTotal, cellMass, Palette.pushWeight,
    Finset.sum_filter, Fin.sum_univ_two]
  fin_cases x <;>
    norm_num [uniformTwo, oneCell, firstIndicator, firstPoint, indicator, splitBySet]

-- 1. One cell has conditional mean 1/2 and energy 1/4.
example : partitionEnergy uniformTwo oneCell firstIndicator = 1 / 4 := by
  norm_num [partitionEnergy, normSq, oneCell_average, Fin.sum_univ_two, uniformTwo]

-- 2. The membership split recovers the indicator and has energy 1/2.
example :
    partitionEnergy uniformTwo (splitBySet oneCell firstPoint) firstIndicator = 1 / 2 := by
  simp only [partitionEnergy, normSq, split_average, Fin.sum_univ_two]
  norm_num [uniformTwo, firstIndicator, firstPoint, indicator]

-- 3. The actual energy increase, rather than just its lower bound, is 1/4.
example : partitionEnergy uniformTwo (splitBySet oneCell firstPoint) firstIndicator -
    partitionEnergy uniformTwo oneCell firstIndicator = 1 / 4 := by
  simp only [partitionEnergy, normSq, oneCell_average, split_average, Fin.sum_univ_two]
  norm_num [uniformTwo, firstIndicator, firstPoint, indicator]

def diracTwo (x : Fin 2) : ℝ := if x = 0 then 1 else 0
def separateLabels (x : Fin 2) : Fin 3 := x.castSucc
def secondIndicator : Fin 2 → ℝ := indicator {1}

theorem diracTwo_probability : Palette.IsProbabilityWeight diracTwo := by
  constructor
  · intro x
    fin_cases x <;> norm_num [diracTwo]
  · norm_num [diracTwo, Fin.sum_univ_two]

-- 4. Label 1 contains a zero-weight point with function value one; label 2 is unused.
example : cellMass diracTwo separateLabels 1 = 0 ∧ secondIndicator 1 = 1 ∧
    (∀ x, separateLabels x ≠ 2) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [cellMass, Palette.pushWeight, Finset.sum_filter, Fin.sum_univ_two]
    norm_num [diracTwo, separateLabels]
  · norm_num [secondIndicator, indicator]
  · intro x
    fin_cases x <;> decide

-- 5. Both the occupied zero-mass cell and unused cell have conditional mean zero.
example : conditionalAverage diracTwo separateLabels secondIndicator 1 = 0 ∧
    cellAverage diracTwo separateLabels secondIndicator 2 = 0 := by
  norm_num [conditionalAverage, cellAverage, cellTotal, cellMass, Palette.pushWeight,
    Finset.sum_filter, Fin.sum_univ_two, diracTwo, separateLabels, secondIndicator, indicator]

-- 6. The refinement identity applies without assuming every weight or cell is positive.
example : partitionEnergy diracTwo (splitBySet separateLabels {1}) secondIndicator -
    partitionEnergy diracTwo separateLabels secondIndicator =
      normSq diracTwo (fun x =>
        conditionalAverage diracTwo (splitBySet separateLabels {1}) secondIndicator x -
          conditionalAverage diracTwo separateLabels secondIndicator x) :=
  partitionEnergy_refinement_identity diracTwo_probability.1 separateLabels
    (splitBySet separateLabels {1}) secondIndicator (splitBySet_refines separateLabels {1})

-- 7. A single L chosen from ε works for every initial three-label partition and test family.
example {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℕ, ∀ (p : Fin 2 → Fin 3) (T : Set (Finset (Fin 2))),
      ∃ N : ℕ, ∃ q : Fin 2 → Fin N,
        N ≤ 3 * 2 ^ L ∧ p.FactorsThrough q ∧
          ApproximatesTests uniformTwo q firstIndicator T ε := by
  obtain ⟨L, hL⟩ := exists_uniform_test_approximation_bound hε
  refine ⟨L, ?_⟩
  intro p T
  simpa only [Fintype.card_fin] using hL (Fin 2) (Fin 3) uniformTwo firstIndicator
    uniformTwo_probability firstIndicator_mem_Icc p T

-- 8. At ε=1/2, five witness steps give the concrete bound 3*2^5=96.
example : ∀ (p : Fin 2 → Fin 3) (T : Set (Finset (Fin 2))),
    ∃ N : ℕ, ∃ q : Fin 2 → Fin N,
      N ≤ 96 ∧ p.FactorsThrough q ∧
        ApproximatesTests uniformTwo q firstIndicator T (1 / 2) := by
  intro p T
  have h := exists_bounded_test_approximation uniformTwo_probability firstIndicator_mem_Icc
    p T (by norm_num : 0 ≤ (1 / 2 : ℝ)) 5 (by norm_num)
  norm_num only [Fintype.card_fin, Nat.reducePow, Nat.reduceMul] at h
  exact h

end Phase14EnergyChecks
