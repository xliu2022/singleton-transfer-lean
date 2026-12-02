module

public import SingletonTransfer.Regularity.BalancedProfileMass

/-!
Actual unequal fibers test the balance loss and the inclusive density
threshold. The small fiber occupies half the labels but only a quarter
of the actual ambient set, so the lower balance factor is necessary.
-/

@[expose] public section

noncomputable section

open SingletonTransfer.Regularity SingletonTransfer.Regularity.ProfileMass
open scoped BigOperators

namespace Phase17ProfileMassChecks

def uneven (x : Fin 4) : Fin 2 := if x.val < 3 then 0 else 1

private theorem fiber_sizes (p : Fin 2) :
    (fiber uneven Finset.univ p).card = if p = 0 then 3 else 1 := by
  fin_cases p <;> norm_num [fiber, uneven, Fin.card_filter_univ_succ]

-- 1. Every actual point is counted once despite unequal fiber sizes.
example : (∑ p : Fin 2, (fiber uneven Finset.univ p).card) = 4 := by
  simpa using sum_card_fiber uneven (Finset.univ : Finset (Fin 4))

-- 2. The lower balance estimate is attained by the one-point fiber.
example : fraction ({1} : Finset (Fin 2)) ≤
    (preimage uneven Finset.univ {1}).card / ((1 - (1 / 2 : ℝ)) * 4) := by
  have h := fraction_le_mass_of_lower uneven (Finset.univ : Finset (Fin 4)) {1}
    (σ := 1 / 2) (by simp) (by norm_num) (by
      intro p
      rw [fiber_sizes]
      split_ifs <;> norm_num)
  simpa using h

-- 3. Omitting the lower balance factor would give a false inequality.
example : (preimage uneven Finset.univ {1}).card / (4 : ℝ) <
    fraction ({1} : Finset (Fin 2)) := by
  norm_num [preimage, uneven, fraction, Fin.card_filter_univ_succ]

-- 4. A regular profile exactly at the density threshold is retained.
example : retainedProfiles uneven Finset.univ ({0, 1} : Finset (Fin 4))
    (fun _ => True) (2 / 3) = {0} := by
  ext p
  fin_cases p <;>
    norm_num [mem_retainedProfiles, fiber, uneven, Fin.card_filter_univ_succ,
      Finset.filter_insert, Finset.filter_singleton]

-- 5. The actual selected host obeys the manuscript's density-loss estimate.
example : (2 : ℝ) / 4 ≤
    fraction (retainedProfiles uneven Finset.univ ({0, 1} : Finset (Fin 4))
      (fun _ => True) (2 / 3)) + 1 / 2 + 2 / 3 := by
  have h := density_le_retained_fraction uneven
    (Ω := (Finset.univ : Finset (Fin 4))) (E := {0, 1})
    (by simp) (Finset.subset_univ _) (fun _ => True)
    (σ := 1 / 2) (τ := 2 / 3) (by norm_num) (by norm_num) (by
      intro p
      rw [fiber_sizes]
      split_ifs <;> norm_num)
  simpa [fraction] using h

end Phase17ProfileMassChecks
