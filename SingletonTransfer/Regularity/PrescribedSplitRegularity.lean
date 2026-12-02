module

public import SingletonTransfer.Regularity.PrescribedCellSplit
public import SingletonTransfer.Regularity.Relative

/-!
# Regular cells at arbitrary prescribed proportions

When the source is regular at its actual density, a piece of prescribed
size `m` has target density `m / |Ω|`. The weighted source discrepancy and
the simultaneous test-count error are kept separate.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.RandomSplit

universe u

variable {X : Type u} [DecidableEq X] {q : ℕ}

/-- Source-normalized prescribed size times the actual source density is
the prescribed ambient density, also when the source is empty. -/
theorem prescribed_density_identity {E Ω : Finset X} {m : ℕ}
    (hEΩ : E ⊆ Ω) (hm : m ≤ E.card) :
    ((m : ℝ) / E.card) * relativeDensity E Ω = (m : ℝ) / Ω.card := by
  by_cases hE : E.card = 0
  · have hm0 : m = 0 := by omega
    simp [hm0]
  · have hE' : (E.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hE
    rw [relativeDensity, Finset.inter_eq_left.mpr hEΩ]
    simp only [div_eq_mul_inv]
    calc
      _ = (m : ℝ) * ((E.card : ℝ)⁻¹ * E.card) * (Ω.card : ℝ)⁻¹ := by ring
      _ = _ := by rw [inv_mul_cancel₀ hE']; ring

/-- Actual test-count approximation transfers discrepancy at an arbitrary
prescribed proportion, with no equal-probability assumption. -/
theorem discrepancyOn_cell_of_prescribed_counts
    {E Ω : Finset X} {test : Finset X → Prop} {m : ℕ} {δ ξ : ℝ}
    (χ : E → Fin q) (c : Fin q) (hEΩ : E ⊆ Ω) (hm : m ≤ E.card)
    (hE : DiscrepancyOn E Ω test (relativeDensity E Ω) δ)
    (hcount : ∀ B, test B → B ⊆ Ω →
      |((cell E χ c ∩ B).card : ℝ) - ((m : ℝ) / E.card) * (E ∩ B).card| ≤
        ξ * Ω.card) :
    DiscrepancyOn (cell E χ c) Ω test ((m : ℝ) / Ω.card)
      (ξ + ((m : ℝ) / E.card) * δ) := by
  intro B hB hBΩ
  let w : ℝ := (m : ℝ) / E.card
  have hw : 0 ≤ w := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hid : discrepancy (cell E χ c) B ((m : ℝ) / Ω.card) =
      (((cell E χ c ∩ B).card : ℝ) - w * (E ∩ B).card) +
        w * discrepancy E B (relativeDensity E Ω) := by
    rw [← prescribed_density_identity hEΩ hm]
    dsimp only [discrepancy, w]
    ring
  rw [hid]
  calc
    _ ≤ |((cell E χ c ∩ B).card : ℝ) - w * (E ∩ B).card| +
        |w * discrepancy E B (relativeDensity E Ω)| := abs_add_le _ _
    _ = |((cell E χ c ∩ B).card : ℝ) - w * (E ∩ B).card| +
        w * |discrepancy E B (relativeDensity E Ω)| := by rw [abs_mul, abs_of_nonneg hw]
    _ ≤ ξ * Ω.card + w * (δ * Ω.card) :=
      add_le_add (hcount B hB hBΩ) (mul_le_mul_of_nonneg_left (hE B hB hBΩ) hw)
    _ = _ := by dsimp only [w]; ring

/-- A prescribed piece is regular when its count and weighted source-error
budgets fit the square of the requested regularity error. -/
theorem regularOn_cell_of_prescribed_counts
    {E Ω : Finset X} {test : Finset X → Prop} {m : ℕ} {δ ξ γ : ℝ}
    (χ : E → Fin q) (c : Fin q) (hEΩ : E ⊆ Ω) (hm : m ≤ E.card)
    (hE : RegularOn E Ω test (relativeDensity E Ω) δ)
    (hδ : 0 ≤ δ) (hΩ : Ω.Nonempty) (hγ : 0 < γ)
    (hbudget : ξ + ((m : ℝ) / E.card) * δ ≤ γ ^ 2)
    (hcount : ∀ B, test B → B ⊆ Ω →
      |((cell E χ c ∩ B).card : ℝ) - ((m : ℝ) / E.card) * (E ∩ B).card| ≤
        ξ * Ω.card) :
    RegularOn (cell E χ c) Ω test ((m : ℝ) / Ω.card) γ := by
  have hdisc := discrepancyOn_cell_of_prescribed_counts χ c hEΩ hm
    (hE.discrepancyOn ⟨relativeDensity_nonneg _ _, relativeDensity_le_one _ _⟩ hδ) hcount
  apply DiscrepancyOn.regularOn (δ := γ) ?_ hΩ hγ
  intro B hB hBΩ
  exact (hdisc B hB hBΩ).trans
    (mul_le_mul_of_nonneg_right hbudget (Nat.cast_nonneg _))

end SingletonTransfer.Regularity.RandomSplit
