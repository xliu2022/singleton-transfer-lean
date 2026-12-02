module

public import SingletonTransfer.Regularity.Relative
public import Mathlib.Data.Finset.SymmDiff

/-!
# Regularity under actual edits

Changing a relation affects every test count by at most the number of edited
points in that test. These exact finite bounds transfer discrepancy and
relative regularity, with an explicit allowance for a changed density target.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

open scoped symmDiff

universe u

variable {X : Type u} [DecidableEq X]

/-- Only points in the symmetric difference can change a finite count. -/
theorem abs_card_sub_card_le_symmDiff (E F : Finset X) :
    |(E.card : ℝ) - F.card| ≤ (E ∆ F).card := by
  have hEF : E.card ≤ (E ∆ F).card + F.card :=
    Finset.card_le_card_sdiff_add_card.trans
      (Nat.add_le_add_right (Finset.card_le_card Finset.symmDiff_subset_sdiff) _)
  have hFE : F.card ≤ (E ∆ F).card + E.card :=
    Finset.card_le_card_sdiff_add_card.trans
      (Nat.add_le_add_right (Finset.card_le_card Finset.symmDiff_subset_sdiff') _)
  have hEF' : (E.card : ℝ) ≤ (E ∆ F).card + F.card := by exact_mod_cast hEF
  have hFE' : (F.card : ℝ) ≤ (E ∆ F).card + E.card := by exact_mod_cast hFE
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem symmDiff_inter_eq (E F B : Finset X) :
    (E ∩ B) ∆ (F ∩ B) = (E ∆ F) ∩ B := by
  ext x
  simp only [Finset.mem_symmDiff, Finset.mem_inter]
  tauto

/-- The edit bound localizes to the actual test set. -/
theorem abs_inter_card_sub_le (E F B : Finset X) :
    |((E ∩ B).card : ℝ) - (F ∩ B).card| ≤ ((E ∆ F) ∩ B).card := by
  simpa only [symmDiff_inter_eq] using abs_card_sub_card_le_symmDiff (E ∩ B) (F ∩ B)

theorem abs_inter_card_sub_le_edits (E F B : Finset X) :
    |((E ∩ B).card : ℝ) - (F ∩ B).card| ≤ (E ∆ F).card :=
  (abs_inter_card_sub_le E F B).trans (by
    exact_mod_cast Finset.card_le_card (Finset.inter_subset_left : (E ∆ F) ∩ B ⊆ E ∆ F))

/-- Multiplying the actual density change by the test size removes its denominator. -/
theorem abs_relativeDensity_sub_mul_card_le (E F B : Finset X) :
    |relativeDensity E B - relativeDensity F B| * (B.card : ℝ) ≤
      ((E ∆ F) ∩ B).card := by
  have habs : |(B.card : ℝ)| = (B.card : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
  calc
    _ = |(relativeDensity E B - relativeDensity F B) * (B.card : ℝ)| := by
      rw [abs_mul, habs]
    _ = |((E ∩ B).card : ℝ) - (F ∩ B).card| := by
      rw [sub_mul, relativeDensity_mul_card, relativeDensity_mul_card]
    _ ≤ _ := abs_inter_card_sub_le E F B

/-- Edits and a target-density shift contribute additively to discrepancy. -/
theorem abs_discrepancy_sub_le (E F B : Finset X) (d d' : ℝ) :
    |discrepancy E B d - discrepancy F B d'| ≤
      ((E ∆ F) ∩ B).card + |d - d'| * B.card := by
  have habs : |(B.card : ℝ)| = (B.card : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
  have heq : discrepancy E B d - discrepancy F B d' =
      (((E ∩ B).card : ℝ) - (F ∩ B).card) - (d - d') * B.card := by
    unfold discrepancy
    ring
  rw [heq]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, habs]
  exact add_le_add (abs_inter_card_sub_le E F B) le_rfl

theorem DiscrepancyOn.mono_error {E Ω : Finset X} {test : Finset X → Prop}
    {d θ θ' : ℝ} (h : DiscrepancyOn E Ω test d θ) (hθ : θ ≤ θ') :
    DiscrepancyOn E Ω test d θ' := by
  intro B hB hBΩ
  exact (h B hB hBΩ).trans (mul_le_mul_of_nonneg_right hθ (Nat.cast_nonneg _))

/-- The edit budget is measured only inside the ambient set. -/
theorem DiscrepancyOn.edit_density {E F Ω : Finset X} {test : Finset X → Prop}
    {d d' θ η σ : ℝ} (h : DiscrepancyOn E Ω test d θ)
    (hedit : (((E ∆ F) ∩ Ω).card : ℝ) ≤ η * Ω.card)
    (hshift : |d - d'| ≤ σ) :
    DiscrepancyOn F Ω test d' (θ + η + σ) := by
  intro B hB hBΩ
  have hlocal : (((E ∆ F) ∩ B).card : ℝ) ≤ η * Ω.card := by
    refine le_trans ?_ hedit
    exact_mod_cast Finset.card_le_card (Finset.inter_subset_inter_left hBΩ)
  have hcard : (B.card : ℝ) ≤ Ω.card := by exact_mod_cast Finset.card_le_card hBΩ
  have hshift' : |d - d'| * (B.card : ℝ) ≤ σ * Ω.card :=
    (mul_le_mul_of_nonneg_left hcard (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hshift (Nat.cast_nonneg _))
  have hdiff := (abs_discrepancy_sub_le E F B d d').trans (add_le_add hlocal hshift')
  have htri : |discrepancy F B d'| ≤
      |discrepancy E B d| + |discrepancy E B d - discrepancy F B d'| := by
    simpa only [sub_sub_cancel] using
      abs_sub (discrepancy E B d) (discrepancy E B d - discrepancy F B d')
  have hold := h B hB hBΩ
  calc
    _ ≤ θ * Ω.card + (η * Ω.card + σ * Ω.card) := htri.trans (add_le_add hold hdiff)
    _ = _ := by ring

theorem DiscrepancyOn.edit {E F Ω : Finset X} {test : Finset X → Prop}
    {d θ η : ℝ} (h : DiscrepancyOn E Ω test d θ)
    (hedit : (((E ∆ F) ∩ Ω).card : ℝ) ≤ η * Ω.card) :
    DiscrepancyOn F Ω test d (θ + η) := by
  simpa only [sub_self, abs_zero, add_zero] using
    h.edit_density (d' := d) (σ := 0) hedit (by simp)

/-- On every sufficiently large actual test, a global edit budget becomes
an additive density error. The empty-ambient case is included. -/
theorem relativeDensity_edit_le {E F Ω B : Finset X} {η ε : ℝ}
    (hη : 0 ≤ η) (hε : 0 < ε) (hBΩ : B ⊆ Ω)
    (hlarge : ε * (Ω.card : ℝ) ≤ B.card)
    (hedit : (((E ∆ F) ∩ Ω).card : ℝ) ≤ η * Ω.card) :
    |relativeDensity E B - relativeDensity F B| ≤ η / ε := by
  by_cases hΩ : Ω.Nonempty
  · have hΩpos : (0 : ℝ) < Ω.card := Nat.cast_pos.mpr hΩ.card_pos
    have hlocal : (((E ∆ F) ∩ B).card : ℝ) ≤ η * Ω.card := by
      refine le_trans ?_ hedit
      exact_mod_cast Finset.card_le_card (Finset.inter_subset_inter_left hBΩ)
    have hcount := (abs_relativeDensity_sub_mul_card_le E F B).trans hlocal
    have hscaled := (mul_le_mul_of_nonneg_left hlarge
      (abs_nonneg (relativeDensity E B - relativeDensity F B))).trans hcount
    apply (le_div_iff₀ hε).mpr
    apply (mul_le_mul_iff_left₀ hΩpos).mp
    simpa only [mul_assoc, mul_comm, mul_left_comm] using hscaled
  · have hΩempty : Ω = ∅ := Finset.not_nonempty_iff_eq_empty.mp hΩ
    have hBempty : B = ∅ := Finset.subset_empty.mp (hΩempty ▸ hBΩ)
    simp only [hBempty, relativeDensity_empty, sub_self, abs_zero]
    exact div_nonneg hη hε.le

/-- A small edit preserves regularity at a possibly shifted target density.
The budget separates the old error, density shift and edit loss. -/
theorem RegularOn.edit_density {E F Ω : Finset X} {test : Finset X → Prop}
    {d d' δ ε η σ : ℝ} (h : RegularOn E Ω test d δ)
    (hδε : δ ≤ ε) (hε : 0 < ε) (hη : 0 ≤ η)
    (hedit : (((E ∆ F) ∩ Ω).card : ℝ) ≤ η * Ω.card)
    (hshift : |d - d'| ≤ σ) (hbudget : δ + σ + η / ε ≤ ε) :
    RegularOn F Ω test d' ε := by
  intro B hB hBΩ hlarge
  have hold := h B hB hBΩ
    ((mul_le_mul_of_nonneg_right hδε (Nat.cast_nonneg _)).trans hlarge)
  have hchange := relativeDensity_edit_le hη hε hBΩ hlarge hedit
  have htri := (abs_sub_le (relativeDensity F B) (relativeDensity E B) d').trans
    (add_le_add le_rfl (abs_sub_le (relativeDensity E B) d d'))
  rw [abs_sub_comm (relativeDensity F B) (relativeDensity E B)] at htri
  have hsum := htri.trans (add_le_add hchange (add_le_add hold hshift))
  linarith

theorem RegularOn.edit {E F Ω : Finset X} {test : Finset X → Prop}
    {d δ ε η : ℝ} (h : RegularOn E Ω test d δ)
    (hδε : δ ≤ ε) (hε : 0 < ε) (hη : 0 ≤ η)
    (hedit : (((E ∆ F) ∩ Ω).card : ℝ) ≤ η * Ω.card)
    (hbudget : δ + η / ε ≤ ε) : RegularOn F Ω test d ε := by
  exact h.edit_density hδε hε hη hedit (by simp : |d - d| ≤ (0 : ℝ))
    (by simpa only [add_zero] using hbudget)

end SingletonTransfer.Regularity
