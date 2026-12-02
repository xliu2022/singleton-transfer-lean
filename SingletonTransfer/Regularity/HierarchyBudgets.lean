module

public import SingletonTransfer.Regularity.EquitableProfileCounts

/-!
# Error budgets for a prescribed finite hierarchy

The alphabet sizes and requested errors are fixed before the vertex classes.
Smaller positive errors can satisfy all prefix counting budgets at once.
This permits successive actual rank extensions without changing old labels.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open scoped BigOperators

universe u v

attribute [local instance] Classical.propDecidable

/-- Adding ranks can only increase the number of independent profiles when
every added alphabet is nonempty. -/
theorem card_profile_mono_rank (I : Type u) [Fintype I] {r s : ℕ}
    (a : ℕ → ℕ) (ha1 : a 1 = 1)
    (ha : ∀ j ∈ Finset.Icc 2 s, 0 < a j) (hrs : r ≤ s) :
    Fintype.card (Profile I r a) ≤ Fintype.card (Profile I s a) := by
  rw [card_profile_from_two I r a ha1, card_profile_from_two I s a ha1]
  apply Finset.prod_le_prod_of_subset_of_one_le₀
  · intro j hj
    rcases Finset.mem_Icc.mp hj with ⟨hj2, hjr⟩
    exact Finset.mem_Icc.mpr ⟨hj2, hjr.trans hrs⟩
  · intro j _
    exact Nat.zero_le _
  · intro j hj _
    exact one_le_pow₀ (ha j hj)

/-- Nonnegative rank errors give monotone prefix sums. -/
theorem hierarchy_error_sum_mono (m : ℕ) {r s : ℕ} (δ : ℕ → ℝ)
    (hδ : ∀ j ∈ Finset.Icc 2 s, 0 ≤ δ j) (hrs : r ≤ s) :
    (∑ j ∈ Finset.Icc 2 r, (m.choose j : ℝ) * δ j) ≤
      ∑ j ∈ Finset.Icc 2 s, (m.choose j : ℝ) * δ j := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro j hj
    rcases Finset.mem_Icc.mp hj with ⟨hj2, hjr⟩
    exact Finset.mem_Icc.mpr ⟨hj2, hjr.trans hrs⟩
  · intro j hj _
    exact mul_nonneg (Nat.cast_nonneg _) (hδ j hj)

/-- A final counting budget implies every prefix budget. -/
theorem hierarchy_prefix_budget (I : Type u) [Fintype I] {r s : ℕ}
    (a : ℕ → ℕ) (δ : ℕ → ℝ) (ha1 : a 1 = 1)
    (ha : ∀ j ∈ Finset.Icc 2 s, 0 < a j)
    (hδ : ∀ j ∈ Finset.Icc 2 s, 0 ≤ δ j) (hrs : r ≤ s)
    (hbudget : (∑ j ∈ Finset.Icc 2 s, ((Fintype.card I).choose j : ℝ) * δ j) ≤
      (1 / 2 : ℝ) / Fintype.card (Profile I s a)) :
    (∑ j ∈ Finset.Icc 2 r, ((Fintype.card I).choose j : ℝ) * δ j) ≤
      (1 / 2 : ℝ) / Fintype.card (Profile I r a) := by
  have har : ∀ j ∈ Finset.Icc 2 r, 0 < a j := by
    intro j hj
    exact ha j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,
      (Finset.mem_Icc.mp hj).2.trans hrs⟩)
  have hLr : (0 : ℝ) < Fintype.card (Profile I r a) :=
    Nat.cast_pos.mpr (card_profile_pos I r a ha1 har)
  have hLrs : (Fintype.card (Profile I r a) : ℝ) ≤ Fintype.card (Profile I s a) := by
    exact_mod_cast card_profile_mono_rank I a ha1 ha hrs
  exact (hierarchy_error_sum_mono (Fintype.card I) δ hδ hrs).trans
    (hbudget.trans (div_le_div_of_nonneg_left (by norm_num) hLr hLrs))

/-- Any requested positive errors admit smaller positive tolerances with
all the prefix budgets needed for the subsequent rank construction. -/
theorem exists_small_hierarchy_errors (I : Type u) [Fintype I] (s : ℕ)
    (a : ℕ → ℕ) (δ : ℕ → ℝ) (ha1 : a 1 = 1)
    (ha : ∀ j ∈ Finset.Icc 2 s, 0 < a j)
    (hδ : ∀ j ∈ Finset.Icc 2 s, 0 < δ j) :
    ∃ ε : ℕ → ℝ,
      (∀ j ∈ Finset.Icc 2 s, 0 < ε j ∧ ε j ≤ δ j) ∧
      (∀ r : ℕ, r ≤ s →
        (∑ j ∈ Finset.Icc 2 r, ((Fintype.card I).choose j : ℝ) * ε j) ≤
          (1 / 2 : ℝ) / Fintype.card (Profile I r a)) := by
  let L : ℝ := Fintype.card (Profile I s a)
  let W : ℝ := ∑ j ∈ Finset.Icc 2 s, ((Fintype.card I).choose j : ℝ)
  have hL : 0 < L := Nat.cast_pos.mpr (card_profile_pos I s a ha1 ha)
  have hW : 0 ≤ W := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  let κ : ℝ := ((1 / 2 : ℝ) / L) / (W + 1)
  have hκ : 0 < κ := by dsimp [κ]; positivity
  let ε : ℕ → ℝ := fun j => min (δ j) κ
  have hε (j : ℕ) (hj : j ∈ Finset.Icc 2 s) : 0 < ε j ∧ ε j ≤ δ j :=
    ⟨lt_min (hδ j hj) hκ, min_le_left _ _⟩
  have hbudget : (∑ j ∈ Finset.Icc 2 s, ((Fintype.card I).choose j : ℝ) * ε j) ≤
      (1 / 2 : ℝ) / Fintype.card (Profile I s a) := by
    calc
      _ ≤ ∑ j ∈ Finset.Icc 2 s, ((Fintype.card I).choose j : ℝ) * κ :=
        Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg _)
      _ = W * κ := by rw [← Finset.sum_mul]
      _ ≤ (W + 1) * κ := mul_le_mul_of_nonneg_right (by linarith) hκ.le
      _ = _ := by
        rw [mul_comm, show κ * (W + 1) = (1 / 2 : ℝ) / L from
          div_mul_cancel₀ _ (by linarith)]
  refine ⟨ε, hε, fun r hrs => ?_⟩
  exact hierarchy_prefix_budget I a ε ha1 ha (fun j hj => (hε j hj).1.le) hrs hbudget

variable {I : Type u} [Fintype I] [LinearOrder I] {V : I → Type v}
  [∀ i, Fintype (V i)] {s : ℕ} {a : ℕ → ℕ}

omit [LinearOrder I] in
/-- Construction at smaller rankwise errors meets the requested errors. -/
theorem RegularCells.mono_error {P : Labeling V s a} {q : Finset I → ℕ}
    {ε δ : ℕ → ℝ} (h : RegularCells P q ε)
    (hle : ∀ j ∈ Finset.Icc 2 s, ε j ≤ δ j) : RegularCells P q δ := by
  intro p X hX2 hXs hΩ
  exact (h p X hX2 hXs hΩ).mono_error
    (hle X.card (Finset.mem_Icc.mpr ⟨hX2, hXs⟩))

end SingletonTransfer.Regularity.ComplexPartition
