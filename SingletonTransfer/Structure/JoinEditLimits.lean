module

public import SingletonTransfer.Structure.JoinSequence

/-!
# Vanishing edit distance is preserved and reflected by rounded joins

The coefficient in the finite reverse inequality converges to the exact
coefficient of Lemma 4.3.  Consequently the same rounded construction
preserves vanishing edits in both directions.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.KGraph

open Filter
open scoped Topology

def roundedEditCoefficient (m q : ℕ) (w b : ℝ) (n : ℕ) : ℝ :=
  let N : ℝ := roundedJoinOrder q w b n
  let M := roundedRootSize w b n
  let δ : ℝ := ((q - 2).descFactorial m : ℝ) * ((M : ℝ) / N) ^ m
  ((n : ℝ) / N)⁻¹ ^ (m + 2) +
    (m + 2 : ℕ) / (δ * (((M - 1 : ℕ) : ℝ) / N) * ((n : ℝ) / N))

theorem editDistance_roundedJoin_le {k n : ℕ} (q : ℕ) (w b : ℝ)
    (B C : KGraph k (Fin n)) (hn : 0 < n) :
    editDistance (roundedJoin q w b B) (roundedJoin q w b C) ≤
      ((n : ℝ) / roundedJoinOrder q w b n) ^ k * editDistance B C := by
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  simpa only [editDistance_roundedJoin, Fintype.card_fin, card_roundedJoinVertex] using
    editDistance_canonicalJoin_le (R := fun _ : Fin q => Fin (roundedRootSize w b n)) B C

theorem editDistance_roundedJoin_reverse {m q n : ℕ} (w b : ℝ)
    (B C : KGraph (m + 2) (Fin n)) (hn : 0 < n) (hm : 0 < m)
    (hq : m + 2 ≤ q) (hM : 1 < roundedRootSize w b n) :
    editDistance B C ≤ roundedEditCoefficient m q w b n *
      editDistance (roundedJoin q w b B) (roundedJoin q w b C) := by
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h := editDistance_data_le_canonicalJoin
    (R := fun _ : Fin q => Fin (roundedRootSize w b n)) B C hm
    (by simpa only [Fintype.card_fin] using hq) (roundedRootSize w b n) hM
    (fun _ => by simp)
  dsimp only at h
  simp only [Fintype.card_fin, card_roundedJoinVertex] at h
  rw [editDistance_roundedJoin]
  convert h using 1
  unfold roundedEditCoefficient
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

theorem tendsto_roundedEditCoefficient {m q : ℕ} (hq : m + 2 ≤ q)
    {w b : ℝ} (hw : 0 < w) (hb : 0 < b) (hmass : b + (q : ℝ) * w = 1)
    {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) :
    Tendsto (fun j => roundedEditCoefficient m q w b (n j)) atTop
      (nhds (b⁻¹ ^ (m + 2) +
        (m + 2 : ℕ) / (((q - 2).descFactorial m : ℝ) * w ^ m * w * b))) := by
  have hd := tendsto_data_div_roundedJoinOrder q hw.le hb hmass hn
  have hr := tendsto_root_div_roundedJoinOrder q hw.le hb hmass hn
  have hrow := tendsto_rootRow_div_roundedJoinOrder q hw hb hmass hn
  have hκ : 0 < ((q - 2).descFactorial m : ℝ) * w ^ m :=
    mul_pos (Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by omega))) (pow_pos hw m)
  exact ((hd.inv₀ hb.ne').pow (m + 2)).add
    (tendsto_const_nhds.div
      (((hr.pow m).const_mul ((q - 2).descFactorial m : ℝ)).mul hrow |>.mul hd)
      (mul_pos (mul_pos hκ hw) hb).ne')

/-- Proposition 4.4's edit equivalence for the actual integer-rounded joins. -/
theorem tendsto_editDistance_roundedJoin_iff {m q : ℕ} (hm : 0 < m) (hq : m + 2 ≤ q)
    {w b : ℝ} (hw : 0 < w) (hb : 0 < b) (hmass : b + (q : ℝ) * w = 1)
    {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (B C : (j : ℕ) → KGraph (m + 2) (Fin (n j))) :
    Tendsto (fun j => editDistance (roundedJoin q w b (B j)) (roundedJoin q w b (C j)))
        atTop (nhds 0) ↔
      Tendsto (fun j => editDistance (B j) (C j)) atTop (nhds 0) := by
  constructor
  · intro h
    have hu := (tendsto_roundedEditCoefficient hq hw hb hmass hn).mul h
    simp only [mul_zero] at hu
    have hbound : ∀ᶠ j in atTop, editDistance (B j) (C j) ≤
        roundedEditCoefficient m q w b (n j) *
          editDistance (roundedJoin q w b (B j)) (roundedJoin q w b (C j)) := by
      filter_upwards [hn.eventually (eventually_ge_atTop 1),
        (tendsto_roundedRootSize hw hb hn).eventually (eventually_ge_atTop 2)] with j hj hM
      exact editDistance_roundedJoin_reverse w b (B j) (C j) (by omega) hm hq (by omega)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
      (Eventually.of_forall fun _ => editDistance_nonneg _ _) hbound
  · intro h
    have hu := ((tendsto_data_div_roundedJoinOrder q hw.le hb hmass hn).pow (m + 2)).mul h
    simp only [mul_zero] at hu
    have hbound : ∀ᶠ j in atTop,
        editDistance (roundedJoin q w b (B j)) (roundedJoin q w b (C j)) ≤
          ((n j : ℝ) / roundedJoinOrder q w b (n j)) ^ (m + 2) * editDistance (B j) (C j) := by
      filter_upwards [hn.eventually (eventually_ge_atTop 1)] with j hj
      exact editDistance_roundedJoin_le q w b (B j) (C j) (by omega)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
      (Eventually.of_forall fun _ => editDistance_nonneg _ _) hbound

/-- A positive eventual separation of the data gives a positive eventual
separation of the joins.  In particular a positive lower limit is preserved. -/
theorem eventually_lower_editDistance_roundedJoin {m q : ℕ}
    (hm : 0 < m) (hq : m + 2 ≤ q)
    {w b : ℝ} (hw : 0 < w) (hb : 0 < b) (hmass : b + (q : ℝ) * w = 1)
    {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (B C : (j : ℕ) → KGraph (m + 2) (Fin (n j)))
    {ε : ℝ} (hε : 0 < ε) (hsep : ∀ᶠ j in atTop, ε ≤ editDistance (B j) (C j)) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ j in atTop,
      η ≤ editDistance (roundedJoin q w b (B j)) (roundedJoin q w b (C j)) := by
  let L : ℝ := b⁻¹ ^ (m + 2) +
    (m + 2 : ℕ) / (((q - 2).descFactorial m : ℝ) * w ^ m * w * b)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hL1 : 0 < L + 1 := by linarith
  refine ⟨ε / (L + 1), div_pos hε hL1, ?_⟩
  have hcoef : ∀ᶠ j in atTop, roundedEditCoefficient m q w b (n j) < L + 1 :=
    (tendsto_roundedEditCoefficient hq hw hb hmass hn).eventually
      (eventually_lt_nhds (by dsimp [L]; linarith : L < L + 1))
  filter_upwards [hsep, hcoef, hn.eventually (eventually_ge_atTop 1),
    (tendsto_roundedRootSize hw hb hn).eventually (eventually_ge_atTop 2)] with j hj hc hn' hM
  apply (div_le_iff₀ hL1).mpr
  have hrev := editDistance_roundedJoin_reverse w b (B j) (C j) (by omega) hm hq (by omega)
  have hup := mul_le_mul_of_nonneg_right hc.le
    (editDistance_nonneg (roundedJoin q w b (B j)) (roundedJoin q w b (C j)))
  nlinarith only [hj, hrev, hup]

/-- One fixed inverse bound works at all sufficiently large orders and
for every pair of data graphs, independently of the sequences compared. -/
theorem exists_uniform_roundedJoin_reverse_bound {k q : ℕ} (hk : 3 ≤ k) (hq : k ≤ q)
    {w b : ℝ} (hw : 0 < w) (hb : 0 < b) (hmass : b + (q : ℝ) * w = 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ B C : KGraph k (Fin n),
      editDistance B C ≤ K * editDistance (roundedJoin q w b B) (roundedJoin q w b C) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  let L : ℝ := b⁻¹ ^ (m + 2) +
    (m + 2 : ℕ) / (((q - 2).descFactorial m : ℝ) * w ^ m * w * b)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hcoef : ∀ᶠ n : ℕ in atTop, roundedEditCoefficient m q w b n < L + 1 :=
    (tendsto_roundedEditCoefficient hq hw hb hmass tendsto_id).eventually
      (eventually_lt_nhds (by dsimp [L]; linarith : L < L + 1))
  have hlarge : ∀ᶠ n : ℕ in atTop,
      0 < n ∧ 1 < roundedRootSize w b n ∧ roundedEditCoefficient m q w b n ≤ L + 1 := by
    filter_upwards [eventually_ge_atTop 1,
      (tendsto_roundedRootSize hw hb tendsto_id).eventually (eventually_ge_atTop 2), hcoef]
      with n hn hM hc
    change 2 ≤ roundedRootSize w b n at hM
    exact ⟨by omega, by omega, hc.le⟩
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp hlarge
  refine ⟨L + 1, by linarith, n₀, ?_⟩
  intro n hn B C
  obtain ⟨hnpos, hM, hc⟩ := hn₀ n hn
  exact (editDistance_roundedJoin_reverse w b B C hnpos (by omega) hq hM).trans
    (mul_le_mul_of_nonneg_right hc (editDistance_nonneg _ _))

end SingletonTransfer.KGraph
