module

public import SingletonTransfer.Regularity.UnionAmplification

/-!
Kernel checks for union amplification, repeated sampled labels, empty
ambient sets, exact second moments, and domination by a larger family.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open SingletonTransfer SingletonTransfer.Regularity
open SingletonTransfer.Reduced.Sampling

namespace Phase21UnionAmplificationChecks

attribute [local instance] Classical.propDecidable

private theorem unit_discrepancy {X : Type} [DecidableEq X]
    (E Ω : Finset X) (test : Finset X → Prop) (q : ℕ) :
    DiscrepancyOn E Ω (IsTestUnion test q) 0 1 := by
  intro S _ hS
  have hcard : (S.card : ℝ) ≤ Ω.card := by exact_mod_cast Finset.card_le_card hS
  simpa only [one_mul] using
    (abs_discrepancy_le_card E S (d := 0) (by norm_num)).trans hcard

-- 1. One sample gives the original ambient discrepancy budget exactly.
example {X B : Type} [Fintype X] [DecidableEq X] [Fintype B] [Nonempty B]
    {E Ω : Finset X} {test : Finset X → Prop} {d δ : ℝ}
    (h : DiscrepancyOn E Ω (IsTestUnion test 1) d δ)
    (hd : d ∈ Set.Icc (0 : ℝ) 1) (A : B → Finset X)
    (hA : ∀ b, test (A b)) (hAΩ : ∀ b, A b ⊆ Ω) :
    |average (fun b => discrepancy E (A b) d)| ≤ δ * (Ω.card : ℝ) := by
  simpa only [Nat.cast_one, div_one, sub_self, zero_div, zero_mul, add_zero] using
    h.average_discrepancy_le_union_overlap (by decide) hd A hA hAΩ

-- 2. Two sample positions may choose the same unique label. Its diagonal
-- overlap is one, and the amplification bound is sharp in this example.
example : |average (fun _b : Unit =>
    discrepancy (Finset.univ : Finset Unit) Finset.univ 0)| ≤ 1 := by
  have h := (unit_discrepancy (Finset.univ : Finset Unit) Finset.univ
    (fun _ => True) 2).average_discrepancy_le_union_overlap
    (by decide) (by norm_num) (fun _b : Unit => Finset.univ)
    (fun _ => True.intro) (fun _ => Finset.Subset.refl _)
  norm_num [average_const] at h ⊢
  exact h

-- 3. The deterministic union comparison includes zero sample positions.
example (E : Finset (Fin 3)) {d : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 1) :
    |(∑ i : Fin 0, discrepancy E (isEmptyElim i) d) - discrepancy E ∅ d| ≤ 0 := by
  have h := UnionAmplification.abs_sum_discrepancy_sub_union_le
    E (fun i : Fin 0 => isEmptyElim i) hd
  simpa using h

-- 4. An empty ambient set permits even a negative discrepancy parameter:
-- every actual test and every overlap is empty.
example : |average (fun _b : Fin 2 =>
    discrepancy ({0} : Finset (Fin 3)) ∅ (1 / 2))| ≤ 0 := by
  have h : DiscrepancyOn ({0} : Finset (Fin 3)) ∅
      (IsTestUnion (fun _ => True) 3) (1 / 2) (-7) := by
    intro S _ hS
    have hzero : S = ∅ := Finset.Subset.antisymm hS (Finset.empty_subset _)
    simp [hzero, discrepancy]
  have hm := h.average_discrepancy_le_union_overlap
    (by decide) (by norm_num) (fun _b : Fin 2 => (∅ : Finset (Fin 3)))
    (fun _ => True.intro) (fun _ => Finset.Subset.refl _)
  simpa only [Finset.card_empty, Nat.cast_zero, Finset.inter_self,
    average_const, mul_zero, zero_div, add_zero] using hm

private def overlaps (b : Fin 3) : Finset (Fin 3) :=
  if b = 0 then {0, 1} else if b = 1 then {1} else {1, 2}

-- 5. The exact coverage probabilities are 1/3, 1, 1/3; their squared
-- sum is 11/9, including all three diagonal label pairs.
example : average (fun b : Fin 3 =>
    average (fun c : Fin 3 => ((overlaps b ∩ overlaps c).card : ℝ))) = 11 / 9 := by
  rw [UnionAmplification.average_pair_intersection_eq_second_moment]
  simp only [average, Fin.sum_univ_succ]
  norm_num [overlaps]

-- 6. Four singleton tests have mean intersection 1/4. Union amplification
-- improves the direct ambient budget 4 to the explicit bound 11/8.
example : |average (fun b : Fin 4 =>
    discrepancy (Finset.univ : Finset (Fin 4)) {b} 0)| ≤ 11 / 8 := by
  have h := (unit_discrepancy (Finset.univ : Finset (Fin 4)) Finset.univ
    (fun _ => True) 4).average_discrepancy_le_union_overlap
    (by decide) (by norm_num) (fun b : Fin 4 => ({b} : Finset (Fin 4)))
    (fun _ => True.intro) (fun _ => Finset.subset_univ _)
  norm_num [average, Fin.sum_univ_succ] at h ⊢
  exact h

private def subfamily (b : Fin 3) : Finset (Fin 3) := if b = 0 then {0} else ∅

-- 7. The dominating family need not be admissible one-tests: its first
-- and last sets have size two, while the tested sets have size at most one.
example : |average (fun b : Fin 3 =>
    discrepancy (Finset.univ : Finset (Fin 3)) (subfamily b) 0)| ≤ 20 / 9 := by
  have h := (unit_discrepancy (Finset.univ : Finset (Fin 3)) Finset.univ
    (fun S => S.card ≤ 1) 3).average_discrepancy_le_of_dominating_second_moment
    (by decide) (by norm_num) subfamily overlaps
    (by intro b; fin_cases b <;> simp [subfamily])
    (fun _ => Finset.subset_univ _)
    (by intro b; fin_cases b <;> simp [subfamily, overlaps])
    (κ := 11 / 9) (by
      simp only [average, Fin.sum_univ_succ]
      norm_num [overlaps])
  norm_num at h
  exact h

-- 8. The second-moment identity itself permits an empty label type.
example (A : Empty → Finset (Fin 3)) :
    average (fun b => average (fun c => ((A b ∩ A c).card : ℝ))) = 0 := by
  rw [UnionAmplification.average_pair_intersection_eq_second_moment]
  simp [average]

end Phase21UnionAmplificationChecks
