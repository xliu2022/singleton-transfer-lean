module

public import SingletonTransfer.Palette.HigherFaceSelectorScalars
public import SingletonTransfer.Palette.DirectedGuardMargin

/-! # Rational catalogue level and a sample order satisfying all clique budgets -/

@[expose] public section

namespace SingletonTransfer.Palette

def higherFaceCatalogueLevel (q : ℕ) : ℚ := 1 - 2 / (2 * (q : ℚ) + 1)

@[simp] theorem higherFaceCatalogueLevel_cast (q : ℕ) :
    (higherFaceCatalogueLevel q : ℝ) = 1 - directedGuardDeficit q := by
  simp only [higherFaceCatalogueLevel, Rat.cast_sub, Rat.cast_one, Rat.cast_div,
    Rat.cast_ofNat, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast, directedGuardDeficit]

theorem higherFaceCatalogue_margin (q : ℕ) (hq : 1 ≤ q) :
    ∃ g : ℝ, 0 < g ∧ 0 ≤ (higherFaceCatalogueLevel q : ℝ) ∧
      (higherFaceCatalogueLevel q : ℝ) + g ≤ 1 ∧
      (higherFaceCatalogueLevel q : ℝ) + g ≤ psi q 0 := by
  obtain ⟨hd, hgap, htop, hbase⟩ := directedGuardMargin q hq
  refine ⟨directedGuardSampleLevel q - (1 - directedGuardDeficit q),
    sub_pos.mpr hgap, ?_, ?_, ?_⟩
  · simpa only [higherFaceCatalogueLevel_cast] using hd
  · simpa only [higherFaceCatalogueLevel_cast, add_sub_cancel] using htop
  · simpa only [higherFaceCatalogueLevel_cast, add_sub_cancel] using hbase.le

theorem exists_higher_face_catalogue_order
    (k T N : ℕ) {r : ℝ} (hr : 0 < r)
    (hclique : (T : ℝ) * (T.choose k : ℝ) * (2 * r) < 1) :
    ∃ n : ℕ, 0 < n ∧ N ≤ n ∧ T ≤ n ∧
      (1 - r) * n ≤ (n : ℝ) - (k - 1 : ℕ) ∧
      (T : ℝ) * (T.choose k : ℝ) *
        (r + ((k - 1).choose 2 : ℝ) / n) < 1 := by
  obtain ⟨L, hL⟩ := exists_nat_gt
    (max ((k - 1 : ℕ) / r : ℝ) (((k - 1).choose 2 : ℝ) / r))
  let n := max 1 (max N (max T L))
  have hn : 0 < n := by omega
  have hLn : L ≤ n := by omega
  have h₁ : (k - 1 : ℕ) / r < (n : ℝ) :=
    (lt_of_le_of_lt (le_max_left _ _) hL).trans_le (Nat.cast_le.mpr hLn)
  have h₂ : ((k - 1).choose 2 : ℝ) / r < (n : ℝ) :=
    (lt_of_le_of_lt (le_max_right _ _) hL).trans_le (Nat.cast_le.mpr hLn)
  have hdegree := (div_lt_iff₀ hr).mp h₁
  have hcollision : ((k - 1).choose 2 : ℝ) / n ≤ r := by
    apply (div_le_iff₀ (Nat.cast_pos.mpr hn)).mpr
    simpa only [mul_comm] using ((div_lt_iff₀ hr).mp h₂).le
  refine ⟨n, hn, by omega, by omega, by nlinarith only [hdegree], ?_⟩
  apply (mul_le_mul_of_nonneg_left (show r + ((k - 1).choose 2 : ℝ) / n ≤ 2 * r by linarith)
    (by positivity : 0 ≤ (T : ℝ) * (T.choose k : ℝ))).trans_lt hclique

end SingletonTransfer.Palette
