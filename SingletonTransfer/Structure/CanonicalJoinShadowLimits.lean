module

public import SingletonTransfer.Structure.CanonicalJoinShadowDensity
public import SingletonTransfer.Structure.DataRecoveryCleanup

/-!
# The shadow limit of actual finite canonical joins

The actual shadow density is normalized by `choose(N,2)`. Equal limiting
root proportions force the limit `1-q*w^2`, independent of the data graphs.
Positive limiting root proportions imply that the root classes needed for
finite pair completion are eventually nonempty.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.KGraph

open Filter
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

universe u v w

/-- Conventional density of the actual two-shadow. -/
def shadowDensity {k : ℕ} {V : Type u} [Fintype V] [DecidableEq V]
    (G : KGraph k V) : ℝ := G.shadowTwo.edgeDensity

variable {m : ℕ} {I : Type v} [Fintype I] [DecidableEq I]
  (Data : ℕ → Type u) (Roots : ℕ → I → Type w)
  [∀ j, Fintype (Data j)] [∀ j, DecidableEq (Data j)]
  [∀ j i, Fintype (Roots j i)] [∀ j i, DecidableEq (Roots j i)]

omit [DecidableEq I] [∀ j, DecidableEq (Data j)] [∀ j i, DecidableEq (Roots j i)] in
private theorem tendsto_join_dataDiagonal
    (hN : Tendsto (fun j => Fintype.card (JoinVertex (Data j) (Roots j))) atTop atTop) :
    Tendsto (fun j => (Fintype.card (Data j) : ℝ) /
      (Fintype.card (JoinVertex (Data j) (Roots j)) : ℝ) ^ 2) atTop (𝓝 0) := by
  apply squeeze_zero (fun _ => by positivity) ?_
    ((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp hN)
  intro j
  dsimp only [Function.comp_apply]
  have hc : Fintype.card (Data j) ≤ Fintype.card (JoinVertex (Data j) (Roots j)) := by
    simp only [JoinVertex, Fintype.card_sum]
    omega
  by_cases hz : Fintype.card (JoinVertex (Data j) (Roots j)) = 0
  · simp only [hz, Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), div_zero, le_refl]
  · have hz' : (Fintype.card (JoinVertex (Data j) (Roots j)) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr hz
    calc
      _ ≤ (Fintype.card (JoinVertex (Data j) (Roots j)) : ℝ) /
          (Fintype.card (JoinVertex (Data j) (Roots j)) : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr hc) (sq_nonneg _)
      _ = _ := by field_simp [hz']

/-- The with-replacement normalization of the genuine shadow has the stated
limit once all roots are eventually nonempty. -/
theorem tendsto_shadowTwo_canonicalJoin_uniformValue
    (B : (j : ℕ) → KGraph (m + 2) (Data j))
    (hm : 0 < m) (hq : m + 2 ≤ Fintype.card I)
    (hN : Tendsto (fun j => Fintype.card (JoinVertex (Data j) (Roots j))) atTop atTop)
    {w : ℝ} (hroot : ∀ i, Tendsto (fun j => (Fintype.card (Roots j i) : ℝ) /
      Fintype.card (JoinVertex (Data j) (Roots j))) atTop (𝓝 w))
    (hR : ∀ᶠ j in atTop, ∀ i, 0 < Fintype.card (Roots j i)) :
    Tendsto (fun j => (canonicalJoin (B j) (Roots j)).shadowTwo.uniformValue)
      atTop (𝓝 (1 - (Fintype.card I : ℝ) * w ^ 2)) := by
  have hsum : Tendsto (fun j => ∑ i : I,
      ((Fintype.card (Roots j i) : ℝ) / Fintype.card (JoinVertex (Data j) (Roots j))) ^ 2)
      atTop (𝓝 ((Fintype.card I : ℝ) * w ^ 2)) := by
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
      tendsto_finsetSum Finset.univ (fun i _ => (hroot i).pow 2)
  have hmodel := (hsum.const_sub 1).sub (tendsto_join_dataDiagonal Data Roots hN)
  simp only [sub_zero] at hmodel
  apply hmodel.congr'
  filter_upwards [hR, hN.eventually (eventually_ge_atTop 1)] with j hj hNj
  exact (shadowTwo_canonicalJoin_uniformValue (B j) hm hq hj (by omega)).symm

/-- Conventional binomial-normalized shadow density has the same limit. -/
theorem tendsto_shadowDensity_canonicalJoin_of_eventually_nonempty_roots
    (B : (j : ℕ) → KGraph (m + 2) (Data j))
    (hm : 0 < m) (hq : m + 2 ≤ Fintype.card I)
    (hN : Tendsto (fun j => Fintype.card (JoinVertex (Data j) (Roots j))) atTop atTop)
    {w : ℝ} (hroot : ∀ i, Tendsto (fun j => (Fintype.card (Roots j i) : ℝ) /
      Fintype.card (JoinVertex (Data j) (Roots j))) atTop (𝓝 w))
    (hR : ∀ᶠ j in atTop, ∀ i, 0 < Fintype.card (Roots j i)) :
    Tendsto (fun j => (canonicalJoin (B j) (Roots j)).shadowDensity)
      atTop (𝓝 (1 - (Fintype.card I : ℝ) * w ^ 2)) := by
  have hu := tendsto_shadowTwo_canonicalJoin_uniformValue Data Roots B hm hq hN hroot hR
  have herr := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp hN
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hu
    (by simpa only [add_zero] using hu.add herr)
  · filter_upwards [hN.eventually (eventually_ge_atTop 2)] with j hj
    exact (canonicalJoin (B j) (Roots j)).shadowTwo.uniformValue_le_edgeDensity (by omega) hj
  · filter_upwards [hN.eventually (eventually_ge_atTop 2)] with j hj
    have h := (canonicalJoin (B j) (Roots j)).shadowTwo.edgeDensity_sub_choose_div_le_uniformValue
      (by omega) hj
    norm_num only [Nat.choose_self, Nat.cast_one] at h
    exact (sub_le_iff_le_add).mp h

/-- No root nonemptiness assumption is needed when their limiting mass is
positive: it follows from the actual finite proportions. -/
theorem tendsto_shadowDensity_canonicalJoin
    (B : (j : ℕ) → KGraph (m + 2) (Data j))
    (hm : 0 < m) (hq : m + 2 ≤ Fintype.card I)
    (hN : Tendsto (fun j => Fintype.card (JoinVertex (Data j) (Roots j))) atTop atTop)
    {w : ℝ} (hw : 0 < w)
    (hroot : ∀ i, Tendsto (fun j => (Fintype.card (Roots j i) : ℝ) /
      Fintype.card (JoinVertex (Data j) (Roots j))) atTop (𝓝 w)) :
    Tendsto (fun j => (canonicalJoin (B j) (Roots j)).shadowDensity)
      atTop (𝓝 (1 - (Fintype.card I : ℝ) * w ^ 2)) := by
  apply tendsto_shadowDensity_canonicalJoin_of_eventually_nonempty_roots
    Data Roots B hm hq hN hroot
  apply Filter.eventually_all.mpr
  intro i
  exact (tendsto_card_atTop_of_positive_fraction
    (fun j => Fintype.card (Roots j i)) hN hw (hroot i)).eventually (eventually_ge_atTop 1)

end SingletonTransfer.KGraph
