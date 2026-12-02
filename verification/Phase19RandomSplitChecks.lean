module

public import SingletonTransfer.Regularity.RandomCellSplitRegularity

/-!
Kernel-checked applications of the random splitting theorem. The tests
cover exact expected counts, sharp single-coordinate influence, actual
fibres, empty sources, simultaneous nonempty tests and regularity transfer.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open SingletonTransfer SingletonTransfer.Regularity
open SingletonTransfer.Regularity.RandomSplit
open SingletonTransfer.Reduced.Sampling

namespace Phase19RandomSplitChecks

-- 1. A two-point test has expected count one under two uniform colours.
example : (∑ χ : Fin 3 → Fin 2,
    colourCount χ {0, 2} 0 * ∏ i, uniformWeight (Fin 2) (χ i)) = 1 := by
  convert mean_colourCount (I := Fin 3) (by decide : 0 < 2) {0, 2} 0 using 1
  norm_num

-- 2. The one-coordinate influence bound can be attained.
example : |colourCount (fun _ : Fin 2 => (0 : Fin 2)) {0, 1} 0 -
    colourCount (Function.update (fun _ : Fin 2 => (0 : Fin 2)) 0 1) {0, 1} 0| = 1 := by
  norm_num [colourCount, Finset.filter_insert, Finset.filter_singleton,
    Function.update]

private def source : Finset (Fin 4) := {0, 1, 2}
private def colouring (x : source) : Fin 2 := if x.val = 1 then 1 else 0

-- 3. Fibres are actual ambient subsets; the fourth ambient point is absent.
example : cell source colouring 0 = {0, 2} ∧ cell source colouring 1 = {1} := by
  constructor <;> ext x <;> rw [RandomSplit.mem_cell] <;> fin_cases x <;>
    simp [source, colouring]

-- 4. Every source point belongs to exactly one actual cell.
example : Finset.univ.biUnion (cell source colouring) = source ∧
    Disjoint (cell source colouring 0) (cell source colouring 1) := by
  exact ⟨biUnion_cells source colouring,
    cells_pairwise_disjoint source colouring (by decide : (0 : Fin 2) ≠ 1)⟩

-- 5. Empty sources do not need a nonempty colour alphabet.
example (S : Fin 2 → Finset (Fin 3)) :
    ∃ χ : (∅ : Finset (Fin 3)) → Fin 0, ∀ c a,
      ((cell ∅ χ c ∩ S a).card : ℝ) = 0 := by
  obtain ⟨χ, hχ⟩ := exists_split_test_counts_empty (q := 0) (∅ : Finset (Fin 3)) rfl S
  refine ⟨χ, fun c a => ?_⟩
  simpa only [Finset.empty_inter, Finset.card_empty, Nat.cast_zero, zero_div] using hχ c a

private theorem concrete_tail : (12 : ℝ) * Real.exp (-(25 / 2 : ℝ)) < 1 := by
  have h : (12 : ℝ) < Real.exp (25 / 2) := by
    have h := Real.add_one_le_exp (25 / 2 : ℝ)
    linarith
  rw [Real.exp_neg, ← div_eq_mul_inv]
  exact (div_lt_one (Real.exp_pos _)).mpr h

-- 6. For any two actual tests on 100 points, one two-colour partition
-- simultaneously controls both tests and both fibre sizes within 25.
example (A B : Finset (Fin 100)) :
    ∃ χ : ↥(Finset.univ : Finset (Fin 100)) → Fin 2,
      (∀ c, |((cell Finset.univ χ c).card : ℝ) - 50| < 25) ∧
      (∀ c, |((cell Finset.univ χ c ∩ A).card : ℝ) - A.card / 2| < 25) ∧
      (∀ c, |((cell Finset.univ χ c ∩ B).card : ℝ) - B.card / 2| < 25) := by
  let S (a : Fin 2) := if a = 0 then A else B
  obtain ⟨χ, hsize, htests⟩ := exists_split_test_counts_and_sizes
    (Finset.univ : Finset (Fin 100)) (by simp) (by decide : 0 < 2) S
    (by norm_num : (0 : ℝ) ≤ 25)
    (by norm_num; exact concrete_tail)
  refine ⟨χ, ?_, ?_, ?_⟩
  · simpa only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat,
      show (100 : ℝ) / 2 = 50 by norm_num] using hsize
  · intro c
    simpa [S] using htests c 0
  · intro c
    simpa [S] using htests c 1

-- 7. Uniform test-count error 1/100 of the ambient size, with source
-- regularity 1/100, gives error 1/5 after splitting into two colours.
example {X : Type} [DecidableEq X] {E Ω : Finset X} {test : Finset X → Prop}
    (χ : E → Fin 2) (c : Fin 2) {d : ℝ}
    (hE : RegularOn E Ω test d (1 / 100)) (hd : d ∈ Set.Icc 0 1)
    (hΩ : Ω.Nonempty)
    (hcount : ∀ B, test B → B ⊆ Ω →
      |((cell E χ c ∩ B).card : ℝ) - (E ∩ B).card / 2| ≤ (1 / 100 : ℝ) * Ω.card) :
    RegularOn (cell E χ c) Ω test (d / 2) (1 / 5) := by
  exact regularOn_cell χ c (by decide) hE hd (by norm_num) hΩ (by norm_num)
    (by norm_num : (1 / 100 : ℝ) + (1 / 100) / 2 ≤ (1 / 5) ^ 2) hcount

end Phase19RandomSplitChecks
