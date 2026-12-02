module

public import SingletonTransfer.Regularity.PackedCellSplit
public import SingletonTransfer.Regularity.PrescribedSplitRegularity

/-!
# Equitable regular colours approximating an arbitrary colour partition

The integer colour packing specifies how much of every old colour belongs
to each new colour. Its prescribed splits control all tests simultaneously.
The old regularity errors and the one-point equitable rounding error then
give regularity at the common reciprocal density.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.RandomSplit

open scoped BigOperators

universe u

variable {X : Type u} [DecidableEq X]

/-- Weighted test counts transfer the actual densities of the old cells
to the prescribed ambient density. Empty old cells contribute zero. -/
theorem discrepancyOn_of_packed_counts {c : ℕ}
    (E : Fin c → Finset X) {F Ω : Finset X} {test : Finset X → Prop}
    (m : Fin c → ℕ) {n : ℕ} {δ ξ : ℝ}
    (hEΩ : ∀ i, E i ⊆ Ω) (hm : ∀ i, m i ≤ (E i).card)
    (hsum : ∑ i, m i = n) (hδ : 0 ≤ δ)
    (hE : ∀ i, DiscrepancyOn (E i) Ω test (relativeDensity (E i) Ω) δ)
    (hcount : ∀ B, test B → B ⊆ Ω →
      |((F ∩ B).card : ℝ) -
        ∑ i, ((m i : ℝ) / (E i).card) * (E i ∩ B).card| ≤ ξ * Ω.card) :
    DiscrepancyOn F Ω test ((n : ℝ) / Ω.card) (ξ + (c : ℝ) * δ) := by
  intro B hB hBΩ
  let w : Fin c → ℝ := fun i => (m i : ℝ) / (E i).card
  have hw0 (i : Fin c) : 0 ≤ w i :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hw1 (i : Fin c) : w i ≤ 1 := by
    apply div_le_one_of_le₀
    · exact_mod_cast hm i
    · exact Nat.cast_nonneg _
  have hdensity : ∑ i, w i * relativeDensity (E i) Ω = (n : ℝ) / Ω.card := by
    simp only [w, prescribed_density_identity (hEΩ _) (hm _)]
    rw [← Finset.sum_div, ← Nat.cast_sum, hsum]
  have hid : discrepancy F B ((n : ℝ) / Ω.card) =
      (((F ∩ B).card : ℝ) - ∑ i, w i * (E i ∩ B).card) +
        ∑ i, w i * discrepancy (E i) B (relativeDensity (E i) Ω) := by
    simp only [discrepancy, mul_sub, ← mul_assoc, Finset.sum_sub_distrib, ← Finset.sum_mul,
      hdensity]
    ring
  have heach (i : Fin c) :
      |w i * discrepancy (E i) B (relativeDensity (E i) Ω)| ≤ δ * Ω.card := by
    rw [abs_mul, abs_of_nonneg (hw0 i)]
    calc
      _ ≤ w i * (δ * Ω.card) :=
        mul_le_mul_of_nonneg_left (hE i B hB hBΩ) (hw0 i)
      _ ≤ 1 * (δ * Ω.card) :=
        mul_le_mul_of_nonneg_right (hw1 i) (mul_nonneg hδ (Nat.cast_nonneg _))
      _ = _ := one_mul _
  rw [hid]
  calc
    _ ≤ |((F ∩ B).card : ℝ) - ∑ i, w i * (E i ∩ B).card| +
        |∑ i, w i * discrepancy (E i) B (relativeDensity (E i) Ω)| := abs_add_le _ _
    _ ≤ ξ * Ω.card + ∑ i, |w i * discrepancy (E i) B (relativeDensity (E i) Ω)| :=
      add_le_add (hcount B hB hBΩ) (Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ξ * Ω.card + ∑ _i : Fin c, δ * Ω.card :=
      add_le_add le_rfl (Finset.sum_le_sum fun i _ => heach i)
    _ = _ := by simp [add_mul, mul_assoc]

omit [DecidableEq X] in
/-- Moving an equitable target density to the common reciprocal density
costs at most one point on every test in the ambient set. -/
theorem equitable_target_density_error (Ω B : Finset X) (hΩ : Ω.Nonempty)
    (hBΩ : B ⊆ Ω) {M : ℕ} (hM : 0 < M) (j : Fin M) :
    |(((equitableTarget Ω.card M j : ℝ) / Ω.card) - (M : ℝ)⁻¹) * B.card| ≤ 1 := by
  have hN : (Ω.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hΩ.card_pos.ne'
  calc
    _ = |((equitableTarget Ω.card M j : ℝ) / Ω.card) - (M : ℝ)⁻¹| * B.card := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg B.card : (0 : ℝ) ≤ B.card)]
    _ ≤ |((equitableTarget Ω.card M j : ℝ) / Ω.card) - (M : ℝ)⁻¹| * Ω.card :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_le_card hBΩ) (abs_nonneg _)
    _ = |(((equitableTarget Ω.card M j : ℝ) / Ω.card) - (M : ℝ)⁻¹) * Ω.card| := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg Ω.card : (0 : ℝ) ≤ Ω.card)]
    _ = |(equitableTarget Ω.card M j : ℝ) - (Ω.card : ℝ) / M| := by
      congr 1
      rw [sub_mul, div_mul_cancel₀ _ hN]
      ring
    _ ≤ 1 := equitableTarget_abs_sub_le_one Ω.card hM j

/-- A regular finite colouring can be approximated by exact equitable
colours of one reciprocal density. The decoder recovers the old colours
except on the explicit packing loss. -/
theorem exists_equitable_colour_approximation_regular {c M : ℕ}
    (Ω : Finset X) (hΩ : Ω.Nonempty) (hc : 0 < c) (hM : 0 < M)
    (f : Ω → Fin c) {test : Finset X → Prop} (T : Finset (Finset X))
    (hcover : ∀ B, test B → B ⊆ Ω → B ∈ T)
    {θ δ γ : ℝ} (hθ : 0 ≤ θ) (hδ : 0 ≤ δ) (hγ : 0 < γ)
    (hround : 1 ≤ θ * Ω.card)
    (hreg : ∀ i, RegularOn (cell Ω f i) Ω test (relativeDensity (cell Ω f i) Ω) δ)
    (hfailure : ∀ i, (labelCell f i).Nonempty →
      2 * (M : ℝ) * (T.card + 1) *
        Real.exp (-2 * (θ * Ω.card) ^ 2 / (labelCell f i).card) < 1)
    (hbudget : (c : ℝ) * (((M : ℝ) + 1) * θ + δ) + θ ≤ γ ^ 2) :
    ∃ (g : Ω → Fin M) (decode : Fin M → Fin c),
      (∀ j, (cell Ω g j).card = equitableTarget Ω.card M j) ∧
      (changedLabels f (decode ∘ g)).card ≤ c * (Ω.card / M + 1) ∧
      (∀ j, RegularOn (cell Ω g j) Ω test (M : ℝ)⁻¹ γ) ∧
      (M ≤ Ω.card → ∀ j, (cell Ω g j).Nonempty) := by
  classical
  obtain ⟨w, decode, g, hrow, hcol, _hmatrix, hsize, hedit, hcounts⟩ :=
    exists_packed_split_test_counts hc f (equitableTarget Ω.card M)
      (by simpa only [Fintype.card_coe] using sum_equitableTarget Ω.card hM)
      (fun j => (equitableTarget_bounds Ω.card M j).2)
      (fun B : T => restrictedTest Ω B.val)
      (mul_nonneg hθ (Nat.cast_nonneg _))
      (by intro i hi; simpa only [Fintype.card_coe] using hfailure i hi)
  have hnewsize (j : Fin M) : (cell Ω g j).card = equitableTarget Ω.card M j := by
    rw [card_cell_labelCell]
    exact hsize j
  refine ⟨g, decode, hnewsize, hedit, ?_, ?_⟩
  · intro j
    have hm (i : Fin c) : w i j ≤ (cell Ω f i).card := by
      rw [card_cell_labelCell, ← hrow i]
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    have hdisc := discrepancyOn_of_packed_counts (fun i => cell Ω f i)
      (fun i => w i j) (fun i => cell_subset Ω f i) hm (hcol j) hδ
      (fun i => (hreg i).discrepancyOn
        ⟨relativeDensity_nonneg _ _, relativeDensity_le_one _ _⟩ hδ)
      (ξ := (c : ℝ) * ((M : ℝ) + 1) * θ) (F := cell Ω g j)
      (by
        intro B hB hBΩ
        have hb := hcounts j ⟨B, hcover B hB hBΩ⟩
        simpa only [← card_cell_inter_labelCell, ← card_cell_labelCell, mul_assoc] using hb)
    apply DiscrepancyOn.regularOn (δ := γ) ?_ hΩ hγ
    intro B hB hBΩ
    have hid : discrepancy (cell Ω g j) B (M : ℝ)⁻¹ =
        discrepancy (cell Ω g j) B ((equitableTarget Ω.card M j : ℝ) / Ω.card) +
          (((equitableTarget Ω.card M j : ℝ) / Ω.card) - (M : ℝ)⁻¹) * B.card := by
      simp only [discrepancy]
      ring
    rw [hid]
    calc
      _ ≤ |discrepancy (cell Ω g j) B ((equitableTarget Ω.card M j : ℝ) / Ω.card)| +
          |(((equitableTarget Ω.card M j : ℝ) / Ω.card) - (M : ℝ)⁻¹) * B.card| :=
        abs_add_le _ _
      _ ≤ ((c : ℝ) * ((M : ℝ) + 1) * θ + (c : ℝ) * δ) * Ω.card + 1 :=
        add_le_add (hdisc B hB hBΩ) (equitable_target_density_error Ω B hΩ hBΩ hM j)
      _ ≤ ((c : ℝ) * (((M : ℝ) + 1) * θ + δ) + θ) * Ω.card := by
        nlinarith [hround]
      _ ≤ γ ^ 2 * Ω.card :=
        mul_le_mul_of_nonneg_right hbudget (Nat.cast_nonneg _)
  · intro hMΩ j
    apply Finset.card_pos.mp
    rw [hnewsize]
    exact equitableTarget_pos hM hMΩ j

end SingletonTransfer.Regularity.RandomSplit
