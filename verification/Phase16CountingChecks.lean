module

public import SingletonTransfer.Regularity.CountingDeletions

/-!
Actual nested constraints: the coarse constraint retains two of four points,
and the finer constraint retains one of those two. Each admissible deletion
has density 1/2, although deleting the coarse constraint first would not.
-/

@[expose] public section

noncomputable section

open SingletonTransfer SingletonTransfer.Regularity SingletonTransfer.Regularity.Counting
open scoped BigOperators

namespace Phase16CountingChecks

def Ω : Finset (Fin 4) := Finset.univ
def E (j : Fin 2) : Finset (Fin 4) := if j = 0 then {0, 1} else {0}
def C (S : Finset (Fin 2)) : ℝ := (constraintsDomain Ω E S).card
def d (_ : Fin 2) : ℝ := 1 / 2
def admissible (S : Finset (Fin 2)) : Prop := 1 ∈ S → 0 ∈ S

theorem domain_singleton (A : Finset (Fin 4)) (F : Fin 2 → Finset (Fin 4)) (j : Fin 2) :
    constraintsDomain A F {j} = F j ∩ A := by
  change constraintsDomain A F (insert j ∅) = _
  rw [constraintsDomain_insert, constraintsDomain_empty]

theorem actual_counts : C ∅ = 4 ∧ C {0} = 2 ∧ C {1} = 1 ∧ C Finset.univ = 1 := by
  norm_num [C, Ω, E, Finset.univ_fin2, constraintsDomain_insert, domain_singleton]

theorem admissible_step : ∀ S : Finset (Fin 2), S ⊆ Finset.univ → admissible S →
    S.Nonempty → ∃ j ∈ S, admissible (S.erase j) ∧
      |C S - d j * C (S.erase j)| ≤ 0 := by
  intro S _ hP hS
  by_cases h1 : 1 ∈ S
  · have h0 : 0 ∈ S := hP h1
    have heq : S = Finset.univ := by
      ext i
      fin_cases i <;> simp [h0, h1]
    subst S
    refine ⟨1, Finset.mem_univ _, ?_, ?_⟩
    · simp [admissible]
    · have he : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
      rw [he, actual_counts.2.2.2, actual_counts.2.1]
      norm_num [d]
  · have h0 : 0 ∈ S := by
      obtain ⟨j, hj⟩ := hS
      fin_cases j
      · exact hj
      · exact (h1 hj).elim
    have heq : S = {0} := by
      ext i
      fin_cases i <;> simp [h0, h1]
    subst S
    refine ⟨0, by simp, ?_, ?_⟩
    · simp [admissible]
    · rw [Finset.erase_singleton, actual_counts.2.1, actual_counts.1]
      norm_num [d]

-- 1. Empty constraint sets retain the entire actual ambient set.
example : C ∅ = 4 := actual_counts.1

-- 2. Admissible deletions recover the exact two-factor product count.
example : |C Finset.univ - (∏ j : Fin 2, d j) * C ∅| ≤ 0 := by
  simpa using approx_product_of_admissible_deletions C admissible Finset.univ d
    (fun _ => 0) (by intro j _; norm_num [d]) (by simp [admissible]) admissible_step

-- 3. The same zero-error estimate fails for the nonadmissible singleton.
example : ¬ |C {1} - d 1 * C ∅| ≤ 0 := by
  rw [actual_counts.2.2.1, actual_counts.1]
  norm_num [d]

-- 4. The product lower bound yields an actual simultaneous solution.
example : (constraintsDomain Ω E Finset.univ).Nonempty := by
  have hpos := positive_of_admissible_deletions C admissible Finset.univ d
    (fun _ => 0) (by intro j _; norm_num [d]) (by simp [admissible]) admissible_step
    (by norm_num [actual_counts.1, Fin.prod_univ_two, d])
  apply Finset.card_pos.mp
  change (0 : ℝ) < (constraintsDomain Ω E Finset.univ).card at hpos
  exact_mod_cast hpos

end Phase16CountingChecks
