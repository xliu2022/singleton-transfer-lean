module

public import SingletonTransfer.Regularity.CountingTelescope

/-!
# Counting along admissible deletions

An actual constraint family may permit discrepancy estimates only when
one removes a maximal constraint. Strong induction follows any admissible
deletion sequence and accumulates the one-step errors additively. This
keeps the product estimate available for downward-closed complexes.
-/

@[expose] public section

namespace SingletonTransfer.Regularity.Counting

open scoped BigOperators

universe u

/-- Multiplication by a density in `[0,1]` does not amplify the previous
counting error. -/
theorem abs_sub_mul_le_of_step {a b c d ε η : ℝ}
    (hd : d ∈ Set.Icc (0 : ℝ) 1)
    (hstep : |a - d * b| ≤ ε) (hprev : |b - c| ≤ η) :
    |a - d * c| ≤ ε + η := by
  have heq : a - d * c = (a - d * b) + d * (b - c) := by ring
  rw [heq]
  calc
    _ ≤ |a - d * b| + |d * (b - c)| := abs_add_le _ _
    _ = |a - d * b| + d * |b - c| := by
      rw [abs_mul, abs_of_nonneg hd.1]
    _ ≤ ε + |b - c| :=
      add_le_add hstep (by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hd.2 (abs_nonneg _))
    _ ≤ ε + η := add_le_add le_rfl hprev

variable {J : Type u} [DecidableEq J]

/-- A product-count estimate only needs a valid deletion at each nonempty
admissible subfamily. The admissibility predicate and the deletion may
depend on the actual subfamily. -/
theorem approx_product_of_admissible_deletions
    (C : Finset J → ℝ) (P : Finset J → Prop) (H : Finset J) (d ε : J → ℝ)
    (hd : ∀ j ∈ H, d j ∈ Set.Icc (0 : ℝ) 1) (hPH : P H)
    (hstep : ∀ S : Finset J, S ⊆ H → P S → S.Nonempty →
      ∃ j ∈ S, P (S.erase j) ∧ |C S - d j * C (S.erase j)| ≤ ε j) :
    |C H - (∏ j ∈ H, d j) * C ∅| ≤ ∑ j ∈ H, ε j := by
  have haux : ∀ S : Finset J, S ⊆ H → P S →
      |C S - (∏ j ∈ S, d j) * C ∅| ≤ ∑ j ∈ S, ε j := by
    intro S
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      intro hSH hPS
      by_cases hS : S = ∅
      · subst S
        simp
      · obtain ⟨j, hj, hPdel, hnew⟩ := hstep S hSH hPS
          (Finset.nonempty_iff_ne_empty.mpr hS)
        have hprev := ih (S.erase j) (Finset.erase_ssubset hj)
          ((Finset.erase_subset j S).trans hSH) hPdel
        rw [← Finset.mul_prod_erase S d hj, ← Finset.add_sum_erase S ε hj]
        simpa only [mul_assoc] using
          abs_sub_mul_le_of_step (hd j (hSH hj)) hnew hprev
  exact haux H (Finset.Subset.refl H) hPH

/-- The corresponding lower count along admissible deletions. -/
theorem lower_bound_of_admissible_deletions
    (C : Finset J → ℝ) (P : Finset J → Prop) (H : Finset J) (d ε : J → ℝ)
    (hd : ∀ j ∈ H, d j ∈ Set.Icc (0 : ℝ) 1) (hPH : P H)
    (hstep : ∀ S : Finset J, S ⊆ H → P S → S.Nonempty →
      ∃ j ∈ S, P (S.erase j) ∧ |C S - d j * C (S.erase j)| ≤ ε j) :
    (∏ j ∈ H, d j) * C ∅ - ∑ j ∈ H, ε j ≤ C H := by
  have h := (abs_le.mp
    (approx_product_of_admissible_deletions C P H d ε hd hPH hstep)).1
  linarith

/-- If the predicted product count exceeds the full error budget,
the actual count is positive. -/
theorem positive_of_admissible_deletions
    (C : Finset J → ℝ) (P : Finset J → Prop) (H : Finset J) (d ε : J → ℝ)
    (hd : ∀ j ∈ H, d j ∈ Set.Icc (0 : ℝ) 1) (hPH : P H)
    (hstep : ∀ S : Finset J, S ⊆ H → P S → S.Nonempty →
      ∃ j ∈ S, P (S.erase j) ∧ |C S - d j * C (S.erase j)| ≤ ε j)
    (hpositive : ∑ j ∈ H, ε j < (∏ j ∈ H, d j) * C ∅) : 0 < C H := by
  have h := lower_bound_of_admissible_deletions C P H d ε hd hPH hstep
  linarith

end SingletonTransfer.Regularity.Counting
