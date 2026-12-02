module

public import SingletonTransfer.Density.JoinDataSize
public import SingletonTransfer.Density.TestTransport
public import SingletonTransfer.Transforms.Psi

/-!
# The upper bound for one-free-coordinate join capacity

The proof is quantitative.  Independent parts force a positive lower bound
for the data part, and actual induced restriction then forces a forbidden copy.
-/

@[expose] public section

namespace SingletonTransfer.JoinDensity

open KGraph TestSystem

universe u v w

variable {k : ℕ} {ι : Type u} {C : ι → Type v}

/-- A strict rational surplus over any forcing density excludes every actual
join partition in sufficiently large, sufficiently accurate test-dense hosts. -/
theorem eventually_no_joinPartition_of_forcing_density
    (F : ∀ i, KGraph k (C i)) (S : TestSystem k) (q : ℕ)
    (f : Fin k) (hf : Avoids S f) (hc : CoversOthers S f)
    {b d : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1)
    (hforce : TestDensity.density F S < b) (hd : d ≤ 1) (hgap : psi q b < d) :
    ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, 0 < N ∧
      ∀ (V : Type w) [Fintype V] [DecidableEq V], N ≤ Fintype.card V →
        ∀ G : KGraph k V, G.TestDense S d η →
          ¬ Nonempty (JoinPartition F G (Fin q)) := by
  obtain ⟨η₀, hη₀, N₀, hN₀⟩ :=
    TestDensity.eventually_embeds_on_finite hb0 hb1.le hforce
  let wstar : ℝ := 1 - (q : ℝ) * (1 - d)
  let g : ℝ := (1 - b) * wstar - (1 - d)
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have hres : (1 - d) * (1 + (q : ℝ) * (1 - b)) < 1 - b := by
    apply (lt_div_iff₀ (psi_denominator_pos q hb1.le)).mp
    dsimp [psi] at hgap
    linarith
  have hg : 0 < g := by dsimp [g, wstar]; nlinarith
  have hws : 0 < wstar := by
    have hp : 0 < (1 - b) * wstar := by dsimp [g] at hg; linarith
    exact (mul_pos_iff.mp hp).elim And.right
      (fun h => False.elim ((not_lt_of_ge (sub_nonneg.mpr hb1.le)) h.1))
  have hgws : g ≤ wstar := by
    have hbws := mul_nonneg hb0 hws.le
    dsimp [g]
    nlinarith
  let ε : ℝ := g / (2 * ((q : ℝ) + 1))
  have hε : 0 < ε := div_pos hg (by positivity)
  have hεeq : ε * (2 * ((q : ℝ) + 1)) = g := by
    dsimp [ε]
    exact div_mul_cancel₀ _ (by positivity)
  have hqε : (q : ℝ) * ε ≤ g / 2 := by nlinarith
  let w : ℝ := 1 - (q : ℝ) * (1 - d + ε)
  have hwdef : w = wstar - (q : ℝ) * ε := by dsimp [w, wstar]; ring
  have hw : 0 < w := by rw [hwdef]; linarith
  have hbw : 1 - d < (1 - b) * w := by
    have hnon := mul_nonneg hb0 (mul_nonneg hq hε.le)
    rw [hwdef]
    dsimp [g] at hqε hg
    nlinarith
  let η : ℝ := min (ε ^ k) (η₀ * w ^ k)
  have hη : 0 < η := lt_min (pow_pos hε _) (mul_pos hη₀ (pow_pos hw _))
  obtain ⟨N, hN⟩ := exists_nat_gt ((N₀ : ℝ) / w + 1)
  have hNpos : 0 < N := by
    have hnon : (0 : ℝ) ≤ (N₀ : ℝ) / w := div_nonneg (Nat.cast_nonneg _) hw.le
    exact_mod_cast (show (0 : ℝ) < N by linarith)
  refine ⟨η, hη, N, hNpos, ?_⟩
  intro V _ _ hn G hG hP
  obtain ⟨P⟩ := hP
  let Z := P.fiber none
  have hnpos : 0 < Fintype.card V := hNpos.trans_le hn
  have hnreal : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr hnpos
  have hZ : w * Fintype.card V ≤ (Z.card : ℝ) := by
    simpa only [Fintype.card_fin] using
      P.data_card_lower hG hd hε (min_le_left _ _) hnpos f hf hc
  have hNratio : (N₀ : ℝ) / w < Fintype.card V := by
    have hnn : (N : ℝ) ≤ Fintype.card V := Nat.cast_le.mpr hn
    linarith
  have hZsize : N₀ ≤ Z.card := by
    have hmul := (div_lt_iff₀ hw).mp hNratio
    exact_mod_cast (show (N₀ : ℝ) ≤ Z.card by nlinarith)
  have hGZ : (G.induce Z).TestDense S b η₀ := by
    apply hG.induce_oneFreeCoordinate_of_bounds Z f hf hc
    · rw [Nat.cast_sub (Finset.card_le_univ Z)]
      have hmul := mul_le_mul_of_nonneg_left hZ (sub_nonneg.mpr hb1.le)
      have hmul' := mul_le_mul_of_nonneg_right hbw.le hnreal.le
      nlinarith
    · calc
        η * (Fintype.card V : ℝ) ^ k ≤
            (η₀ * w ^ k) * (Fintype.card V : ℝ) ^ k :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (pow_nonneg hnreal.le _)
        _ = η₀ * (w * Fintype.card V) ^ k := by rw [mul_pow]; ring
        _ ≤ η₀ * (Z.card : ℝ) ^ k := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (mul_nonneg hw.le hnreal.le) hZ _) hη₀.le
  obtain ⟨i, hi⟩ := hN₀ Z (by simpa using hZsize) (G.induce Z) hGZ
  exact P.data_fiber_free i hi

end SingletonTransfer.JoinDensity
