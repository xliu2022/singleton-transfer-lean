module

public import SingletonTransfer.Density.DirectedJoinLower

/-! Actual models below each transformed admissible density give the transformed supremum. -/

@[expose] public section

namespace SingletonTransfer.DirectedDensity

universe u v w z
variable {ι : Type u} {C : ι → Type v} {J : Type w} {D : J → Type z}

theorem psi_admissible_le_density_of_lower_models
    (F : ∀ i, Palette 3 (C i)) (B : ∀ j, Palette 3 (D j))
    (hB : ∀ j, (B j).tuples.Nonempty) (q : ℕ)
    (hmodels : ∀ a, admissible F a → ∀ b, b < psi q a → realizable B b)
    {a : ℝ} (ha : admissible F a) : psi q a ≤ density B := by
  by_contra hn
  obtain ⟨b,hdb,hbp⟩ := exists_between (lt_of_not_ge hn)
  have hb0 := (density_nonneg hB).trans hdb.le
  have hb1 := hbp.le.trans (psi_le_one q ha.2.1)
  exact (not_le_of_gt hdb) (le_density ⟨hb0,hb1,hmodels a ha b hbp⟩)

theorem psi_le_density_of_lower_models
    (F : ∀ i, Palette 3 (C i)) (B : ∀ j, Palette 3 (D j))
    (hF : ∀ i, (F i).tuples.Nonempty) (hB : ∀ j, (B j).tuples.Nonempty) (q : ℕ)
    (hmodels : ∀ a, admissible F a → ∀ b, b < psi q a → realizable B b) :
    psi q (density F) ≤ density B := by
  by_contra hn
  have hlt : density B < psi q (density F) := lt_of_not_ge hn
  obtain ⟨a,ha,hacut⟩ := exists_admissible_gt hF
    (show density F-(psi q (density F)-density B) < density F by linarith only [hlt])
  have haa := le_density ha
  have hdena := psi_denominator_ge_one q ha.2.1
  have hdenb := psi_denominator_ge_one q (density_le_one hF)
  have hprod : 1 ≤ (1+(q : ℝ)*(1-a))*(1+(q : ℝ)*(1-density F)) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hdena) (sub_nonneg.mpr hdenb),hdena,hdenb]
  have hdiff : psi q (density F)-psi q a ≤ density F-a := by
    rw [psi_sub_psi q ha.2.1 (density_le_one hF)]
    exact div_le_self (sub_nonneg.mpr haa) hprod
  have halower := psi_admissible_le_density_of_lower_models F B hB q hmodels ha
  linarith only [hacut,hdiff,halower]

end SingletonTransfer.DirectedDensity
