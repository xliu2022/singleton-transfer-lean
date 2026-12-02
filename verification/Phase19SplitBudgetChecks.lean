module

public import SingletonTransfer.Regularity.FaceTestCount
public import SingletonTransfer.Regularity.SplitSizeBounds
public import SingletonTransfer.Regularity.BalancedCellSplit

/-!
Kernel checks for the actual face-test count, the quantitative size cutoff,
the ambient/source tail comparison and exact equitable splitting.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open SingletonTransfer SingletonTransfer.Regularity
open SingletonTransfer.Regularity.FacePartition
open SingletonTransfer.Regularity.RandomSplit

namespace Phase19SplitBudgetChecks

-- 1. Two clusters of order three have nine actual crossing assignments.
example (e : Face 2 (Fin 4)) :
    Fintype.card (LocalVertices (fun _ : Fin 4 => Fin 3) e.val) = 9 := by
  simp [LocalVertices, e.property]

-- 2. One lower-face test on three two-point clusters has 64 witness codes.
example : Fintype.card (∀ X : Face 1 (Fin 3),
    Fin 1 → Finset (LocalVertices (fun _ : Fin 3 => Fin 2) X.val)) = 64 := by
  have hlocal (X : Face 1 (Fin 3)) :
      Fintype.card (LocalVertices (fun _ : Fin 3 => Fin 2) X.val) = 2 := by
    simp [LocalVertices, X.property]
  calc
    _ = ∏ X : Face 1 (Fin 3), (2 ^ Fintype.card
        (LocalVertices (fun _ : Fin 3 => Fin 2) X.val)) ^ 1 := by
      simp only [Fintype.card_pi, Fintype.card_finset, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
    _ = 64 := by simp [hlocal]

-- 3. Passing from codes to actual unions can only reduce this count.
example (e : Face 2 (Fin 3)) :
    (faceTestFamily (V := fun _ : Fin 3 => Fin 2) 1 e).card ≤ 64 := by
  have h := card_faceTestFamily_le_pow
    (fun _ : Fin 3 => le_rfl : ∀ _i, Fintype.card (Fin 2) ≤ 2) 1 e
  norm_num at h ⊢
  exact h

-- 4. Restricting to an actual ambient set and adding its size test costs at most one.
example (e : Face 2 (Fin 3)) (Ω : Finset (LocalVertices (fun _ : Fin 3 => Fin 2) e.val)) :
    (splittingTestFamily 1 e Ω).card ≤ 65 := by
  have h := card_splittingTestFamily_le
    (fun _ : Fin 3 => le_rfl : ∀ _i, Fintype.card (Fin 2) ≤ 2) 1 e Ω
  norm_num at h ⊢
  exact h

-- 5. An explicit class order controls both tails, two colours and 2^10+1 tests.
example : (4 : ℝ) * (2 ^ 10 + 1) * Real.exp (-100) < 1 := by
  have h8 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8)
  have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  have h := SplitSizeBounds.union_bound_lt_one
    (k := 2) (n := 10) (q := 2) (C := 1) (b := 1)
    (by decide) (by decide) (by decide) (by norm_num; linarith)
  norm_num at h ⊢
  exact h

-- 6. The denominator is the actual source size, bounded by the ambient size.
example : Real.exp (-2 * ((1 / 10 : ℝ) * 25) ^ 2 / 20) ≤
    Real.exp (-(2 * (1 / 10 : ℝ) ^ 2) * 5 ^ 2) := by
  simpa only [mul_one, Nat.cast_ofNat] using SplitSizeBounds.tail_le_ambient_tail
    (m := 20) (M := 25) (n := 5) (k := 2) (θ := 1 / 10) (ρ := 1)
    (by decide) (by decide) (by norm_num)

-- 7. Absorbing the rounding term gives exactly the advertised discrepancy budget.
example : ((3 : ℝ) + 1) * ((1 / 100 : ℝ) * 300) + 3 ≤
    ((3 : ℝ) + 2) * (1 / 100 : ℝ) * 300 := by
  exact equitable_count_error_le (q := 3) (M := 300) (by norm_num)

-- 8. Empty sources have exact empty equitable cells, with no tail assumption.
example (S : Fin 2 → Finset (Fin 3)) :
    ∃ χ : (∅ : Finset (Fin 3)) → Fin 2,
      (∀ c, (cell ∅ χ c).card = 0) ∧
      (∀ c a, |((cell ∅ χ c ∩ S a).card : ℝ)| ≤ 2) := by
  obtain ⟨χ, hsize, htests⟩ := exists_equitable_split_test_counts
    (∅ : Finset (Fin 3)) (by decide : 0 < 2) S (η := 0) (by norm_num)
    (by intro h; simp at h)
  refine ⟨χ, ?_, ?_⟩
  · simpa [equitableTarget] using hsize
  · simpa only [Finset.empty_inter, Finset.card_empty, Nat.cast_zero, zero_div,
      sub_zero, mul_zero, zero_add, Nat.cast_ofNat] using htests

end Phase19SplitBudgetChecks
