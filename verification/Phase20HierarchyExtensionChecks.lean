module

public import SingletonTransfer.Regularity.HierarchyExtension

/-!
Kernel checks for a uniform two-rank extension preserving arbitrary initial
pair labels, and for actual realization of every resulting complete profile.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open SingletonTransfer SingletonTransfer.Regularity
open SingletonTransfer.Regularity.ComplexPartition

namespace Phase20HierarchyExtensionChecks

attribute [local instance] Classical.propDecidable

local instance : DecidableEq (Fin 4) := fun x y => Classical.propDecidable (x = y)

private def alphabets (j : ℕ) : ℕ := if j = 1 then 1 else 2
private def errors (_ : ℕ) : ℝ := 1 / 131072

private theorem alphabets_pos : ∀ j ∈ Finset.Icc 2 4, 0 < alphabets j := by
  intro j hj
  have hj1 : j ≠ 1 := by have := (Finset.mem_Icc.mp hj).1; omega
  simp [alphabets, hj1]

private theorem errors_pos : ∀ j ∈ Finset.Icc 2 4, 0 < errors j := by
  intro j _
  norm_num [errors]

private theorem prefix_budget : ∀ t : ℕ, t ≤ 4 →
    (∑ j ∈ Finset.Icc 2 t, ((Fintype.card (Fin 4)).choose j : ℝ) * errors j) ≤
      (1 / 2 : ℝ) / Fintype.card (Profile (Fin 4) t alphabets) := by
  intro t ht
  rw [card_profile (Fin 4) t alphabets]
  interval_cases t <;> norm_num [alphabets, errors, Nat.choose,
    Finset.sum_Icc_succ_top, Finset.prod_Icc_succ_top]

-- 1. One cutoff works for all initial admissible pair labels, and adding
-- triple and quadruple layers leaves those exact original labels unchanged.
example : ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ (V : Fin 4 → Type) [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)],
      (∀ i, Fintype.card (V i) = n) →
      ∀ P : Labeling V 2 alphabets,
        RegularCells P (fun _ => 1) errors → EquitableCells P →
        ∃ Q : Labeling V 4 alphabets,
          Q.truncate (by decide : 2 ≤ 4) = P ∧
          RegularCells Q (fun _ => 1) errors ∧ EquitableCells Q := by
  exact exists_hierarchy_extension_with_prefix_budgets (Fin 4) 2 4 alphabets 1 errors
    (by decide) (by decide) (by simp [alphabets]) alphabets_pos (by decide)
    errors_pos prefix_budget

-- 2. Every one of the 2^11 independent complete profiles is realized after
-- the same kind of initial-data-preserving extension.
example : Fintype.card (Profile (Fin 4) 4 alphabets) = 2048 ∧
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ (V : Fin 4 → Type) [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)],
        (∀ i, Fintype.card (V i) = n) →
        ∀ P : Labeling V 2 alphabets,
          RegularCells P (fun _ => 1) errors → EquitableCells P →
          ∃ Q : Labeling V 4 alphabets,
            Q.truncate (by decide : 2 ≤ 4) = P ∧
            ∀ p : Profile (Fin 4) 4 alphabets, (fiber Q p).Nonempty := by
  refine ⟨by
    rw [card_profile (Fin 4) 4 alphabets]
    norm_num [alphabets, Nat.choose, Finset.prod_Icc_succ_top], ?_⟩
  obtain ⟨N, hN⟩ := exists_balanced_hierarchy_extension_bound (Fin 4) 2 4 alphabets 1 errors
    (by decide) (by decide) (by simp [alphabets]) alphabets_pos (by decide)
    errors_pos prefix_budget
  refine ⟨N, ?_⟩
  intro n hn V _ _ hsize P hPreg hPeq
  obtain ⟨Q, hQP, _hQreg, _hQeq, hprofiles⟩ := hN n hn V hsize P hPreg hPeq
  exact ⟨Q, hQP, fun p => (hprofiles p).2.2⟩

end Phase20HierarchyExtensionChecks
