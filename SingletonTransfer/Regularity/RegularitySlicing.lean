module

public import SingletonTransfer.Regularity.RegularityEdits
public import SingletonTransfer.Regularity.UnionDiscrepancy

/-!
# Restricting and changing the ambient set

Restriction keeps the relation fixed and changes the normalization and test
threshold by the exact ratio of ambient sizes. A separate extension theorem
allows new ambient points when intersecting a new test with the old ambient
set gives an admissible old test. Neither statement assumes that an arbitrary
subset of a regular relation remains regular.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

universe u

variable {X : Type u} [DecidableEq X]

/-- Restriction of discrepancy with the precise ambient-size budget. -/
theorem DiscrepancyOn.restrict_ambient {E Ω Ω' : Finset X}
    {test : Finset X → Prop} {d θ θ' : ℝ}
    (h : DiscrepancyOn E Ω test d θ) (hsub : Ω' ⊆ Ω)
    (hbudget : θ * (Ω.card : ℝ) ≤ θ' * Ω'.card) :
    DiscrepancyOn E Ω' test d θ' := by
  intro B hB hBΩ'
  exact (h B hB (hBΩ'.trans hsub)).trans hbudget

/-- The old test threshold must fit inside the new test threshold. -/
theorem RegularOn.restrict_ambient {E Ω Ω' : Finset X}
    {test : Finset X → Prop} {d δ ε : ℝ}
    (h : RegularOn E Ω test d δ) (hsub : Ω' ⊆ Ω) (hδε : δ ≤ ε)
    (hscale : δ * (Ω.card : ℝ) ≤ ε * Ω'.card) :
    RegularOn E Ω' test d ε := by
  intro B hB hBΩ' hlarge
  exact (h B hB (hBΩ'.trans hsub) (hscale.trans hlarge)).trans hδε

/-- Restriction and recentering use separate threshold and error budgets. -/
theorem RegularOn.restrict_ambient_density {E Ω Ω' : Finset X}
    {test : Finset X → Prop} {d d' δ ε σ : ℝ}
    (h : RegularOn E Ω test d δ) (hsub : Ω' ⊆ Ω)
    (hscale : δ * (Ω.card : ℝ) ≤ ε * Ω'.card)
    (hshift : |d - d'| ≤ σ) (hbudget : δ + σ ≤ ε) :
    RegularOn E Ω' test d' ε := by
  intro B hB hBΩ' hlarge
  have hold := h B hB (hBΩ'.trans hsub) (hscale.trans hlarge)
  exact ((abs_sub_le (relativeDensity E B) d d').trans
    (add_le_add hold hshift)).trans hbudget

/-- Restricting to a proportion at least `α` costs a factor `1 / α`. -/
theorem RegularOn.slice {E Ω Ω' : Finset X} {test : Finset X → Prop}
    {d δ α : ℝ} (h : RegularOn E Ω test d δ) (hsub : Ω' ⊆ Ω)
    (hδ : 0 ≤ δ) (hα : 0 < α) (hα1 : α ≤ 1)
    (hsize : α * (Ω.card : ℝ) ≤ Ω'.card) :
    RegularOn E Ω' test d (δ / α) := by
  have hδε : δ ≤ δ / α := (le_div_iff₀ hα).mpr (by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hα1 hδ)
  have hscale := mul_le_mul_of_nonneg_left hsize (div_nonneg hδ hα.le)
  have hcancel : δ / α * α = δ := div_mul_cancel₀ _ hα.ne'
  rw [← mul_assoc, hcancel] at hscale
  exact h.restrict_ambient hsub hδε hscale

/-- A sufficiently large restricted ambient test already satisfies the
original density error; this estimate does not pay the slicing factor. -/
theorem RegularOn.slice_density_le {E Ω Ω' : Finset X} {test : Finset X → Prop}
    {d δ α : ℝ} (h : RegularOn E Ω test d δ) (hsub : Ω' ⊆ Ω)
    (hsize : α * (Ω.card : ℝ) ≤ Ω'.card) (htest : test Ω') (hδα : δ ≤ α) :
    |relativeDensity E Ω' - d| ≤ δ :=
  h Ω' htest hsub
    ((mul_le_mul_of_nonneg_right hδα (Nat.cast_nonneg _)).trans hsize)

/-- The sharp standard slicing budget separates the enlarged test threshold
`δ / α` from the recentered density error `2 * δ`. -/
theorem RegularOn.slice_at_density_max {E Ω Ω' : Finset X}
    {test : Finset X → Prop} {d δ α : ℝ}
    (h : RegularOn E Ω test d δ) (hsub : Ω' ⊆ Ω)
    (hδ : 0 ≤ δ) (hα : 0 < α)
    (hsize : α * (Ω.card : ℝ) ≤ Ω'.card) (htest : test Ω') (hδα : δ ≤ α) :
    RegularOn E Ω' test (relativeDensity E Ω') (max (δ / α) (2 * δ)) := by
  have hscale := mul_le_mul_of_nonneg_left hsize (div_nonneg hδ hα.le)
  have hcancel : δ / α * α = δ := div_mul_cancel₀ _ hα.ne'
  rw [← mul_assoc, hcancel] at hscale
  have hshift : |d - relativeDensity E Ω'| ≤ δ := by
    rw [abs_sub_comm]
    exact h.slice_density_le hsub hsize htest hδα
  apply h.restrict_ambient_density hsub
    (hscale.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))) hshift
  simpa only [two_mul] using le_max_right (δ / α) (2 * δ)

/-- Changing only the prescribed density consumes its absolute displacement. -/
theorem RegularOn.shift_density {E Ω : Finset X} {test : Finset X → Prop}
    {d d' δ ε σ : ℝ} (h : RegularOn E Ω test d δ) (hδε : δ ≤ ε)
    (hshift : |d - d'| ≤ σ) (hbudget : δ + σ ≤ ε) :
    RegularOn E Ω test d' ε := by
  intro B hB hBΩ hlarge
  have hold := h B hB hBΩ
    ((mul_le_mul_of_nonneg_right hδε (Nat.cast_nonneg _)).trans hlarge)
  exact ((abs_sub_le (relativeDensity E B) d d').trans
    (add_le_add hold hshift)).trans hbudget

/-- If the ambient set itself is a test, its actual density is within `δ`
of the prescribed density, and recentering costs at most another `δ`. -/
theorem RegularOn.recenter {E Ω : Finset X} {test : Finset X → Prop}
    {d δ : ℝ} (h : RegularOn E Ω test d δ)
    (hΩ : test Ω) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    RegularOn E Ω test (relativeDensity E Ω) (2 * δ) := by
  have hshift : |d - relativeDensity E Ω| ≤ δ := by
    rw [abs_sub_comm]
    exact h.ambient hΩ hδ1
  exact h.shift_density (by linarith) hshift (by linarith)

/-- The usual slicing conclusion centered at the actual density of the
restricted ambient set. The density comparison is justified by testing `Ω'`. -/
theorem RegularOn.slice_at_density {E Ω Ω' : Finset X}
    {test : Finset X → Prop} {d δ α : ℝ}
    (h : RegularOn E Ω test d δ) (hsub : Ω' ⊆ Ω)
    (hδ : 0 ≤ δ) (hα : 0 < α) (hα1 : α ≤ 1)
    (hsize : α * (Ω.card : ℝ) ≤ Ω'.card)
    (htest : test Ω') (hδα : δ ≤ α) :
    RegularOn E Ω' test (relativeDensity E Ω') (2 * δ / α) := by
  have hs := h.slice hsub hδ hα hα1 hsize
  have hsmall : δ / α ≤ 1 := (div_le_one hα).mpr hδα
  simpa only [mul_div_assoc] using hs.recenter htest (div_nonneg hδ hα.le) hsmall

/-- New ambient points cost at most one unit of discrepancy per point.
The test-intersection hypothesis is essential: the old estimate is applied
to `B ∩ Ω`, rather than to an unverified new test. -/
theorem DiscrepancyOn.edit_ambient {E Ω Ω' : Finset X}
    {test test' : Finset X → Prop} {d θ θ' : ℝ}
    (h : DiscrepancyOn E Ω test d θ) (hd : d ∈ Set.Icc (0 : ℝ) 1)
    (hinter : ∀ B, test' B → test (B ∩ Ω))
    (hbudget : θ * (Ω.card : ℝ) + (Ω' \ Ω).card ≤ θ' * Ω'.card) :
    DiscrepancyOn E Ω' test' d θ' := by
  intro B hB hBΩ'
  have hunion : (B ∩ Ω) ∪ (B \ Ω) = B := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hinterempty : (B ∩ Ω) ∩ (B \ Ω) = ∅ := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.notMem_empty, iff_false]
    tauto
  have hsplit : discrepancy E B d =
      discrepancy E (B ∩ Ω) d + discrepancy E (B \ Ω) d := by
    calc
      _ = discrepancy E ((B ∩ Ω) ∪ (B \ Ω)) d := by rw [hunion]
      _ = _ := by rw [discrepancy_union, hinterempty]; simp [discrepancy]
  have hout : B \ Ω ⊆ Ω' \ Ω := by
    intro x hx
    exact Finset.mem_sdiff.mpr ⟨hBΩ' (Finset.mem_sdiff.mp hx).1,
      (Finset.mem_sdiff.mp hx).2⟩
  have hcard : ((B \ Ω).card : ℝ) ≤ (Ω' \ Ω).card := by
    exact_mod_cast Finset.card_le_card hout
  rw [hsplit]
  exact ((abs_add_le _ _).trans (add_le_add
    (h _ (hinter B hB) Finset.inter_subset_right)
    ((abs_discrepancy_le_card E _ hd).trans hcard))).trans hbudget

/-- A square final budget converts the ambient-edit estimate back to
relative regularity on a nonempty new ambient set. -/
theorem RegularOn.edit_ambient {E Ω Ω' : Finset X}
    {test test' : Finset X → Prop} {d δ ε : ℝ}
    (h : RegularOn E Ω test d δ) (hd : d ∈ Set.Icc (0 : ℝ) 1) (hδ : 0 ≤ δ)
    (hinter : ∀ B, test' B → test (B ∩ Ω))
    (hΩ' : Ω'.Nonempty) (hε : 0 < ε)
    (hbudget : δ * (Ω.card : ℝ) + (Ω' \ Ω).card ≤ ε ^ 2 * Ω'.card) :
    RegularOn E Ω' test' d ε :=
  ((h.discrepancyOn hd hδ).edit_ambient hd hinter hbudget).regularOn hΩ' hε

end SingletonTransfer.Regularity
