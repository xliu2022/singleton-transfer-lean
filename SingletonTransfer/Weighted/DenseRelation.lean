module

public import SingletonTransfer.Weighted.Kernel

/-!
# Deficits and weighted Hall inequalities for dense relations

The manuscript's dense row and column hypotheses imply the complete weighted
Hall criterion for the required deficit transport. This file proves that
criterion; it does not assume or assert transport existence from the criterion.
-/

@[expose] public section

namespace SingletonTransfer.WeightedKernel

open scoped BigOperators

universe u
variable {X : Type u} [Fintype X]

noncomputable def allowed (G : X → X → Prop) (x y : X) : ℝ := by
  classical
  exact if G x y then 1 else 0

noncomputable def missing (G : X → X → Prop) (x y : X) : ℝ := by
  classical
  exact if G x y then 0 else 1

omit [Fintype X] in
theorem allowed_nonneg (G : X → X → Prop) (x y : X) : 0 ≤ allowed G x y := by
  classical
  simp only [allowed]
  split <;> norm_num

omit [Fintype X] in
theorem missing_nonneg (G : X → X → Prop) (x y : X) : 0 ≤ missing G x y := by
  classical
  simp only [missing]
  split <;> norm_num

theorem rowMass_nonneg {μ : X → ℝ} {K : X → X → ℝ}
    (hμ : ∀ x, 0 ≤ μ x) (hK : ∀ x y, 0 ≤ K x y) (x : X) :
    0 ≤ rowMass μ K x := Finset.sum_nonneg fun y _ => mul_nonneg (hμ y) (hK x y)

theorem columnMass_nonneg {μ : X → ℝ} {K : X → X → ℝ}
    (hμ : ∀ x, 0 ≤ μ x) (hK : ∀ x y, 0 ≤ K x y) (y : X) :
    0 ≤ columnMass μ K y := Finset.sum_nonneg fun x _ => mul_nonneg (hμ x) (hK x y)

theorem rowMass_allowed (G : X → X → Prop) {μ : X → ℝ}
    (hμ : Palette.IsProbabilityWeight μ) (x : X) :
    rowMass μ (allowed G) x = 1 - rowMass μ (missing G) x := by
  classical
  have h : rowMass μ (allowed G) x + rowMass μ (missing G) x = 1 := by
    rw [rowMass, rowMass, ← Finset.sum_add_distrib, ← hμ.2]
    apply Finset.sum_congr rfl
    intro y _
    by_cases hxy : G x y <;> simp [allowed, missing, hxy]
  linarith

theorem columnMass_allowed (G : X → X → Prop) {μ : X → ℝ}
    (hμ : Palette.IsProbabilityWeight μ) (y : X) :
    columnMass μ (allowed G) y = 1 - columnMass μ (missing G) y := by
  classical
  have h : columnMass μ (allowed G) y + columnMass μ (missing G) y = 1 := by
    rw [columnMass, columnMass, ← Finset.sum_add_distrib, ← hμ.2]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hxy : G x y <;> simp [allowed, missing, hxy]
  linarith

noncomputable def rowDeficit (μ : X → ℝ) (G : X → X → Prop) (ε : ℝ) (x : X) : ℝ :=
  ε + (1 - ε) * rowMass μ (missing G) x

noncomputable def columnDeficit (μ : X → ℝ) (G : X → X → Prop) (ε : ℝ) (y : X) : ℝ :=
  ε + (1 - ε) * columnMass μ (missing G) y

private theorem deficit_bounds {ε a : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (ha : 0 ≤ a) (haε : a ≤ ε) : ε ≤ ε + (1 - ε) * a ∧
      ε + (1 - ε) * a ≤ 2 * ε := by
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr hε1) ha]
  · nlinarith [mul_nonneg hε ha]

theorem rowDeficit_bounds {μ : X → ℝ} (hμ : ∀ x, 0 ≤ μ x)
    (G : X → X → Prop) {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hrow : ∀ x, rowMass μ (missing G) x ≤ ε) (x : X) :
    ε ≤ rowDeficit μ G ε x ∧ rowDeficit μ G ε x ≤ 2 * ε :=
  deficit_bounds hε hε1 (rowMass_nonneg hμ (missing_nonneg G) x) (hrow x)

theorem columnDeficit_bounds {μ : X → ℝ} (hμ : ∀ x, 0 ≤ μ x)
    (G : X → X → Prop) {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hcol : ∀ y, columnMass μ (missing G) y ≤ ε) (y : X) :
    ε ≤ columnDeficit μ G ε y ∧ columnDeficit μ G ε y ≤ 2 * ε :=
  deficit_bounds hε hε1 (columnMass_nonneg hμ (missing_nonneg G) y) (hcol y)

theorem sum_mul_rowMass_eq_sum_mul_columnMass (μ : X → ℝ) (K : X → X → ℝ) :
    (∑ x, μ x * rowMass μ K x) = ∑ y, μ y * columnMass μ K y := by
  simp only [rowMass, columnMass, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem deficit_total_eq (μ : X → ℝ) (G : X → X → Prop) (ε : ℝ) :
    (∑ x, μ x * rowDeficit μ G ε x) = ∑ y, μ y * columnDeficit μ G ε y := by
  simp only [rowDeficit, columnDeficit, mul_add, Finset.sum_add_distrib]
  congr 1
  calc
    (∑ x, μ x * ((1 - ε) * rowMass μ (missing G) x)) =
        (1 - ε) * ∑ x, μ x * rowMass μ (missing G) x := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ = (1 - ε) * ∑ y, μ y * columnMass μ (missing G) y := by
      rw [sum_mul_rowMass_eq_sum_mul_columnMass]
    _ = ∑ y, μ y * ((1 - ε) * columnMass μ (missing G) y) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      ring

noncomputable def neighbors (G : X → X → Prop) (S : Finset X) : Finset X := by
  classical
  exact Finset.univ.filter (fun y => ∃ x ∈ S, G x y)

@[simp] theorem mem_neighbors {G : X → X → Prop} {S : Finset X} {y : X} :
    y ∈ neighbors G S ↔ ∃ x ∈ S, G x y := by
  classical
  simp [neighbors]

/-- A row set of mass greater than the missing-column bound meets every column. -/
theorem neighbors_eq_univ_of_mass_gt {μ : X → ℝ} (hμ : ∀ x, 0 ≤ μ x)
    (G : X → X → Prop) {ε : ℝ}
    (hcol : ∀ y, columnMass μ (missing G) y ≤ ε) (S : Finset X)
    (hS : ε < ∑ x ∈ S, μ x) : neighbors G S = Finset.univ := by
  classical
  apply Finset.eq_univ_of_forall
  intro y
  by_contra hy
  have hn (x : X) (hx : x ∈ S) : ¬ G x y := fun h => hy (mem_neighbors.mpr ⟨x, hx, h⟩)
  have he : (∑ x ∈ S, μ x) = ∑ x ∈ S, μ x * missing G x y := by
    apply Finset.sum_congr rfl
    intro x hx
    simp [missing, hn x hx]
  have hle : (∑ x ∈ S, μ x) ≤ columnMass μ (missing G) y := by
    rw [he]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun x _ _ => mul_nonneg (hμ x) (missing_nonneg G x y))
  exact (not_lt_of_ge (hle.trans (hcol y))) hS

/-- The neighborhood of a nonempty row set contains the neighbors of any one
of its rows and consequently has mass at least `1 - ε`. -/
theorem neighbors_mass_ge {μ : X → ℝ} (hμ : Palette.IsProbabilityWeight μ)
    (G : X → X → Prop) {ε : ℝ}
    (hrow : ∀ x, rowMass μ (missing G) x ≤ ε) (S : Finset X)
    (hS : S.Nonempty) : 1 - ε ≤ ∑ y ∈ neighbors G S, μ y := by
  classical
  obtain ⟨x, hx⟩ := hS
  have hle : rowMass μ (allowed G) x ≤ ∑ y ∈ neighbors G S, μ y := by
    simp only [rowMass, neighbors, Finset.sum_filter]
    apply Finset.sum_le_sum
    intro y _
    by_cases hxy : G x y
    · have hn : ∃ z ∈ S, G z y := ⟨x, hx, hxy⟩
      simp [allowed, hxy, hn]
    · simp only [allowed, hxy, ite_false, mul_zero]
      split
      · exact hμ.1 y
      · exact le_rfl
  rw [rowMass_allowed G hμ x] at hle
  linarith [hrow x]

/-- The complete weighted Hall inequality for the deficit masses used in the
manuscript. This is the hypothesis needed by a finite transport existence theorem. -/
theorem dense_deficit_hall {μ : X → ℝ} (hμ : Palette.IsProbabilityWeight μ)
    (G : X → X → Prop) {ε : ℝ} (hε : 0 < ε) (hε3 : ε ≤ 1 / 3)
    (hrow : ∀ x, rowMass μ (missing G) x ≤ ε)
    (hcol : ∀ y, columnMass μ (missing G) y ≤ ε) (S : Finset X) :
    (∑ x ∈ S, μ x * rowDeficit μ G ε x) ≤
      ∑ y ∈ neighbors G S, μ y * columnDeficit μ G ε y := by
  classical
  have hε1 : ε ≤ 1 := by linarith
  have ha := rowDeficit_bounds hμ.1 G hε.le hε1 hrow
  have hb := columnDeficit_bounds hμ.1 G hε.le hε1 hcol
  by_cases hlarge : ε < ∑ x ∈ S, μ x
  · rw [neighbors_eq_univ_of_mass_gt hμ.1 G hcol S hlarge,
      ← deficit_total_eq]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun x _ _ => mul_nonneg (hμ.1 x) (hε.le.trans (ha x).1))
  · by_cases hS : S.Nonempty
    · have hsmall : (∑ x ∈ S, μ x) ≤ ε := le_of_not_gt hlarge
      have hl : (∑ x ∈ S, μ x * rowDeficit μ G ε x) ≤ 2 * ε ^ 2 := by
        calc
          (∑ x ∈ S, μ x * rowDeficit μ G ε x) ≤ ∑ x ∈ S, μ x * (2 * ε) :=
            Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (ha x).2 (hμ.1 x)
          _ = (∑ x ∈ S, μ x) * (2 * ε) := (Finset.sum_mul _ _ _).symm
          _ ≤ ε * (2 * ε) := mul_le_mul_of_nonneg_right hsmall (by positivity)
          _ = 2 * ε ^ 2 := by ring
      have hr : ε * (1 - ε) ≤
          ∑ y ∈ neighbors G S, μ y * columnDeficit μ G ε y := by
        calc
          ε * (1 - ε) ≤ ε * ∑ y ∈ neighbors G S, μ y :=
            mul_le_mul_of_nonneg_left (neighbors_mass_ge hμ G hrow S hS) hε.le
          _ = ∑ y ∈ neighbors G S, μ y * ε := by rw [Finset.mul_sum]; simp [mul_comm]
          _ ≤ ∑ y ∈ neighbors G S, μ y * columnDeficit μ G ε y :=
            Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hb y).1 (hμ.1 y)
      have he : 2 * ε ^ 2 ≤ ε * (1 - ε) := by
        nlinarith [mul_nonneg hε.le (sub_nonneg.mpr hε3)]
      exact hl.trans (he.trans hr)
    · have he : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
      simp [he, neighbors]

end SingletonTransfer.WeightedKernel
