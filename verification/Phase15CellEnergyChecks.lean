module

public import SingletonTransfer.Regularity.CellEnergy

/-!
Actual four-point computations for signed cell witnesses. Opposite
discrepancies cancel in the unsigned sum but not in the signed test used
by the energy-increment proof. All computations are kernel proofs over ℝ.
-/

@[expose] public section

noncomputable section

open SingletonTransfer SingletonTransfer.Regularity SingletonTransfer.WeightedKernel
open scoped BigOperators

namespace Phase15CellEnergyChecks

def μ (_ : Fin 4) : ℝ := 1 / 4
def p (x : Fin 4) : Fin 2 := if x.val < 2 then 0 else 1
def E : Finset (Fin 4) := {0, 2}
def f : Fin 4 → ℝ := indicator E
def S (a : Fin 2) : Finset (Fin 4) := if a = 0 then {0} else {3}
def residual (x : Fin 4) : ℝ := f x - conditionalAverage μ p f x
def D (a : Fin 2) : ℝ := inner μ residual (indicator (S a))
def c (a : Fin 2) : ℝ := if a = 0 then 1 else -1
def g (x : Fin 4) : ℝ := ∑ a, c a * indicator (S a) x

theorem coarse_average (x : Fin 4) : conditionalAverage μ p f x = 1 / 2 := by
  simp only [conditionalAverage, cellAverage, cellTotal, cellMass, Palette.pushWeight,
    Finset.sum_filter, Fin.sum_univ_succ]
  fin_cases x <;>
    norm_num [μ, p, f, E, indicator]

theorem fine_average (x : Fin 4) : conditionalAverage μ id f x = f x := by
  simp only [conditionalAverage, cellAverage, cellTotal, cellMass, Palette.pushWeight,
    Finset.sum_filter, Fin.sum_univ_succ]
  fin_cases x <;>
    norm_num [μ, f, E, indicator]

theorem discrepancy_values : D 0 = 1 / 8 ∧ D 1 = -1 / 8 := by
  simp only [D, inner, residual, coarse_average]
  norm_num [Fin.sum_univ_succ, μ, S, f, E, indicator]

-- 1. Two actual cells have deviations with opposite signs.
example : D 0 = 1 / 8 ∧ D 1 = -1 / 8 := discrepancy_values

-- 2. Summing without the signs would erase all of this information.
example : (∑ a, D a) = 0 ∧ (∑ a, |D a|) = 1 / 4 := by
  norm_num [Fin.sum_univ_two, discrepancy_values.1, discrepancy_values.2]

-- 3. The signed combination has exactly the witness mass as its square norm.
example : normSq μ g = 1 / 2 ∧ inner μ residual g = 1 / 4 := by
  simp only [normSq, inner, residual, coarse_average]
  norm_num [g, Fin.sum_univ_succ,
    μ, c, S, f, E, indicator]

-- 4. The actual coarse and refined energies are 1/4 and 1/2.
example : partitionEnergy μ p f = 1 / 4 ∧ partitionEnergy μ id f = 1 / 2 := by
  simp only [partitionEnergy, normSq, coarse_average, fine_average]
  norm_num [Fin.sum_univ_succ, μ, f, E, indicator]

-- 5. The general δ⁴ lemma applies to these actual witnesses at δ=1/2.
example : partitionEnergy μ p f + (1 / 2 : ℝ) ^ 4 ≤ partitionEnergy μ id f := by
  apply cell_witness_energy_increment_of_mass (p := p) (q := id) (f := f)
    (S := S) (J := Finset.univ) (δ := 1 / 2)
  · intro x
    norm_num [μ]
  · intro x y h
    exact congrArg p h
  · intro a x hx
    fin_cases a <;> simp [S] at hx <;> subst x <;> norm_num [p]
  · intro a _ x y h
    exact congrArg (indicator (S a)) h
  · norm_num
  · intro a _
    simp only [cellMass, Palette.pushWeight, Finset.sum_filter, Fin.sum_univ_succ]
    fin_cases a <;>
      norm_num [mass, μ, p, S]
  · intro a _
    change (1 / 2 : ℝ) * mass μ (S a) ≤ |D a|
    fin_cases a <;>
      norm_num [mass, S, μ, discrepancy_values.1, discrepancy_values.2]
  · simp only [cellMass, Palette.pushWeight, Finset.sum_filter, Fin.sum_univ_succ]
    norm_num [μ, p]

end Phase15CellEnergyChecks
