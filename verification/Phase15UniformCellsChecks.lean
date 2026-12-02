module

public import SingletonTransfer.Regularity.UniformCells

@[expose] public section

open SingletonTransfer SingletonTransfer.Regularity SingletonTransfer.WeightedKernel
open SingletonTransfer.Reduced.Sampling

noncomputable section

namespace Phase15UniformCellChecks

def p (_ : Fin 4) : Fin 2 := 0
def E : Finset (Fin 4) := {0, 1}

example : cellMass (uniformWeight (Fin 4)) p 0 = 1 := by
  rw [cellMass_uniform]
  norm_num [labelCell, p]

example : cellAverage (uniformWeight (Fin 4)) p (indicator E) 0 = 1 / 2 := by
  rw [cellAverage_uniform_indicator]
  norm_num [relativeDensity, labelCell, p, E]

example : cellAverage (uniformWeight (Fin 4)) p (indicator E) 1 = 0 := by
  rw [cellAverage_uniform_indicator]
  norm_num [relativeDensity, labelCell, p]

example : mass (uniformWeight (Fin 4)) E = 1 / 2 := by
  rw [mass_uniform]
  norm_num [E]

example : inner (uniformWeight (Fin 4))
    (fun x => indicator E x - conditionalAverage (uniformWeight (Fin 4)) p (indicator E) x)
    (indicator E) = 1 / 4 := by
  rw [inner_uniform_cell_discrepancy p E 0 (by simp [labelCell, p])]
  norm_num [discrepancy, relativeDensity, labelCell, p, E]

theorem irregular : ¬ RegularOn E (labelCell p 0) (fun _ => True)
    (relativeDensity E (labelCell p 0)) (1 / 4) := by
  intro h
  have ht := h E trivial (by simp [labelCell, p]) (by
    norm_num [labelCell, p, E])
  norm_num [relativeDensity, labelCell, p, E] at ht

example : ∃ S : Finset (Fin 4), True ∧ S ⊆ labelCell p 0 ∧
    (1 / 4 : ℝ) * cellMass (uniformWeight (Fin 4)) p 0 ≤ mass (uniformWeight (Fin 4)) S ∧
    (1 / 4 : ℝ) * mass (uniformWeight (Fin 4)) S ≤
      |inner (uniformWeight (Fin 4))
        (fun x => indicator E x - conditionalAverage (uniformWeight (Fin 4)) p (indicator E) x)
        (indicator S)| :=
  exists_uniform_cell_witness p E 0 (fun _ => True) irregular

end Phase15UniformCellChecks
