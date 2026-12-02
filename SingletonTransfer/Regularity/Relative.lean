module

public import SingletonTransfer.Weighted.BoxMean

/-!
# Relative regularity and unnormalized discrepancies

All quantities are actual finite counts. Relative density is zero on an
empty ambient set. Regularity controls density on large tests; the equivalent
discrepancy estimates control every test, including small and empty ones.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

universe u

variable {X : Type u} [DecidableEq X]

/-- The fraction of elements of the ambient set that belong to the relation. -/
def relativeDensity (E B : Finset X) : ℝ := (E ∩ B).card / (B.card : ℝ)

/-- The difference between the actual count and the prescribed density. -/
def discrepancy (E B : Finset X) (d : ℝ) : ℝ := (E ∩ B).card - d * B.card

theorem relativeDensity_nonneg (E B : Finset X) : 0 ≤ relativeDensity E B :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem relativeDensity_le_one (E B : Finset X) : relativeDensity E B ≤ 1 := by
  apply div_le_one_of_le₀
  · exact_mod_cast Finset.card_le_card (Finset.inter_subset_right : E ∩ B ⊆ B)
  · exact Nat.cast_nonneg _

@[simp] theorem relativeDensity_empty (E : Finset X) : relativeDensity E ∅ = 0 := by
  simp [relativeDensity]

/-- Multiplication by the ambient size also works for an empty ambient set. -/
theorem relativeDensity_mul_card (E B : Finset X) :
    relativeDensity E B * (B.card : ℝ) = (E ∩ B).card := by
  by_cases hB : B.card = 0
  · have he : B = ∅ := Finset.card_eq_zero.mp hB
    simp [he, relativeDensity]
  · exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hB)

theorem discrepancy_eq (E B : Finset X) (d : ℝ) :
    discrepancy E B d = (relativeDensity E B - d) * (B.card : ℝ) := by
  rw [sub_mul, relativeDensity_mul_card]
  rfl

theorem abs_discrepancy_eq (E B : Finset X) (d : ℝ) :
    |discrepancy E B d| = |relativeDensity E B - d| * (B.card : ℝ) := by
  have hcard : |(B.card : ℝ)| = B.card := abs_of_nonneg (Nat.cast_nonneg _)
  rw [discrepancy_eq, abs_mul, hcard]

/-- Any relation has discrepancy at most the entire test size at a density
parameter in `[0,1]`. -/
theorem abs_discrepancy_le_card (E B : Finset X) {d : ℝ} (hd : d ∈ Set.Icc 0 1) :
    |discrepancy E B d| ≤ B.card := by
  have hcount : ((E ∩ B).card : ℝ) ≤ B.card := by
    exact_mod_cast Finset.card_le_card (Finset.inter_subset_right : E ∩ B ⊆ B)
  have hnonneg : (0 : ℝ) ≤ (E ∩ B).card := Nat.cast_nonneg _
  have hsize : (0 : ℝ) ≤ B.card := Nat.cast_nonneg _
  have hd0 := mul_nonneg hd.1 hsize
  have hd1 := mul_le_mul_of_nonneg_right hd.2 hsize
  apply abs_le.mpr
  dsimp only [discrepancy]
  constructor <;> nlinarith

/-- Every sufficiently large permitted test has the prescribed relative
density up to the specified error. -/
def RegularOn (E Ω : Finset X) (test : Finset X → Prop) (d δ : ℝ) : Prop :=
  ∀ B, test B → B ⊆ Ω → δ * (Ω.card : ℝ) ≤ B.card →
    |relativeDensity E B - d| ≤ δ

/-- Every permitted test has small unnormalized edge-count discrepancy. -/
def DiscrepancyOn (E Ω : Finset X) (test : Finset X → Prop) (d θ : ℝ) : Prop :=
  ∀ B, test B → B ⊆ Ω → |discrepancy E B d| ≤ θ * (Ω.card : ℝ)

theorem RegularOn.mono_tests {E Ω : Finset X} {test test' : Finset X → Prop}
    {d δ : ℝ} (h : RegularOn E Ω test d δ) (hsub : ∀ B, test' B → test B) :
    RegularOn E Ω test' d δ :=
  fun B hB hBΩ hlarge => h B (hsub B hB) hBΩ hlarge

theorem RegularOn.mono_error {E Ω : Finset X} {test : Finset X → Prop}
    {d δ δ' : ℝ} (h : RegularOn E Ω test d δ) (hδ : δ ≤ δ') :
    RegularOn E Ω test d δ' := by
  intro B hB hBΩ hlarge
  have hlarge' : δ * (Ω.card : ℝ) ≤ B.card :=
    (mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg _)).trans hlarge
  exact (h B hB hBΩ hlarge').trans hδ

/-- Relative regularity on large tests supplies an absolute discrepancy
bound on every test. The small-test case uses only `0 ≤ d ≤ 1`. -/
theorem RegularOn.discrepancyOn {E Ω : Finset X} {test : Finset X → Prop}
    {d δ : ℝ} (h : RegularOn E Ω test d δ) (hd : d ∈ Set.Icc 0 1)
    (hδ : 0 ≤ δ) : DiscrepancyOn E Ω test d δ := by
  intro B hB hBΩ
  by_cases hlarge : δ * (Ω.card : ℝ) ≤ B.card
  · rw [abs_discrepancy_eq]
    calc
      _ ≤ δ * (B.card : ℝ) :=
        mul_le_mul_of_nonneg_right (h B hB hBΩ hlarge) (Nat.cast_nonneg _)
      _ ≤ δ * (Ω.card : ℝ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_le_card hBΩ) hδ
  · exact (abs_discrepancy_le_card E B hd).trans (le_of_not_ge hlarge)

/-- A discrepancy error `δ²` implies relative regularity with error `δ`
on every test occupying at least a `δ` fraction of a nonempty ambient set. -/
theorem DiscrepancyOn.regularOn {E Ω : Finset X} {test : Finset X → Prop}
    {d δ : ℝ} (h : DiscrepancyOn E Ω test d (δ ^ 2))
    (hΩ : Ω.Nonempty) (hδ : 0 < δ) : RegularOn E Ω test d δ := by
  intro B hB hBΩ hlarge
  have hΩpos : (0 : ℝ) < Ω.card := Nat.cast_pos.mpr hΩ.card_pos
  have hBpos : (0 : ℝ) < B.card := (mul_pos hδ hΩpos).trans_le hlarge
  have hb := h B hB hBΩ
  rw [abs_discrepancy_eq] at hb
  have hscale := mul_le_mul_of_nonneg_left hlarge hδ.le
  apply (mul_le_mul_iff_left₀ hBpos).mp
  nlinarith

/-- The ambient density itself is close to the target when the ambient set
is an allowed test and the regularity error is at most one. -/
theorem RegularOn.ambient {E Ω : Finset X} {test : Finset X → Prop}
    {d δ : ℝ} (h : RegularOn E Ω test d δ) (hΩ : test Ω) (hδ : δ ≤ 1) :
    |relativeDensity E Ω - d| ≤ δ := by
  apply h Ω hΩ (Finset.Subset.refl _)
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg Ω.card)

end SingletonTransfer.Regularity
