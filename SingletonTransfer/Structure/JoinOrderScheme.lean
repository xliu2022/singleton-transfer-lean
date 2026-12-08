module

public import SingletonTransfer.Structure.JoinRootRounding
public import SingletonTransfer.Structure.JoinRounding
public import SingletonTransfer.Structure.EditEquiv

/-!
# Canonical joins at every prescribed ambient order

The data order is exactly `floor(b*N)`.  Each root order is `floor(w*N)`,
except that the first root receives the bounded rounding remainder.
The resulting graph is on `Fin N` for every `N`, including zero.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.KGraph

open Filter
open scoped Topology BigOperators
attribute [local instance] Classical.propDecidable

/-- A concrete choice of the data and root orders at every ambient order. -/
structure JoinOrderScheme (q : ℕ) where
  dataOrder : ℕ → ℕ
  rootOrder : ℕ → Fin q → ℕ
  totalOrder : ∀ N, dataOrder N + ∑ i, rootOrder N i = N

namespace JoinOrderScheme

variable {k q : ℕ}

def vertexEquiv (S : JoinOrderScheme q) (N : ℕ) :
    JoinVertex (Fin (S.dataOrder N)) (fun i => Fin (S.rootOrder N i)) ≃ Fin N :=
  Fintype.equivOfCardEq (by
    simpa only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin] using S.totalOrder N)

def join (S : JoinOrderScheme q) (N : ℕ)
    (B : KGraph k (Fin (S.dataOrder N))) : KGraph k (Fin N) :=
  (canonicalJoin B (fun i => Fin (S.rootOrder N i))).relabel (S.vertexEquiv N)

theorem editDistance_join_le (S : JoinOrderScheme q) (N : ℕ) (hD : 0 < S.dataOrder N)
    (B C : KGraph k (Fin (S.dataOrder N))) :
    editDistance (S.join N B) (S.join N C) ≤
      ((S.dataOrder N : ℝ) / N) ^ k * editDistance B C := by
  let : Nonempty (Fin (S.dataOrder N)) := ⟨⟨0, hD⟩⟩
  unfold join
  rw [editDistance_relabel_equiv]
  simpa only [Fintype.card_fin, Fintype.card_sum, Fintype.card_sigma, S.totalOrder N] using
    editDistance_canonicalJoin_le B C (R := fun i => Fin (S.rootOrder N i))

theorem dataOrder_le (S : JoinOrderScheme q) (N : ℕ) : S.dataOrder N ≤ N := by
  have h := S.totalOrder N
  omega

end JoinOrderScheme

def floorJoinDataOrder (b : ℝ) (N : ℕ) : ℕ := ⌊b * N⌋₊

def floorJoinBaseRootOrder (w : ℝ) (N : ℕ) : ℕ := ⌊w * N⌋₊

def floorJoinRootOrder (q : ℕ) (hq : 0 < q) (b w : ℝ) (N : ℕ) (i : Fin q) : ℕ :=
  floorJoinBaseRootOrder w N +
    if i = ⟨0, hq⟩ then N - (floorJoinDataOrder b N + q * floorJoinBaseRootOrder w N) else 0

theorem floorJoin_used_le {q : ℕ} {b w : ℝ} (hb : 0 ≤ b) (hw : 0 ≤ w)
    (hmass : b + (q : ℝ) * w = 1) (N : ℕ) :
    floorJoinDataOrder b N + q * floorJoinBaseRootOrder w N ≤ N := by
  have hd := Nat.floor_le (mul_nonneg hb (Nat.cast_nonneg N))
  have hr := mul_le_mul_of_nonneg_left
    (Nat.floor_le (mul_nonneg hw (Nat.cast_nonneg N))) (Nat.cast_nonneg q : (0 : ℝ) ≤ q)
  have he : b * N + (q : ℝ) * (w * N) = N := by nlinarith only [hmass]
  have h : ((floorJoinDataOrder b N + q * floorJoinBaseRootOrder w N : ℕ) : ℝ) ≤ N := by
    simp only [Nat.cast_add, Nat.cast_mul, floorJoinDataOrder, floorJoinBaseRootOrder]
    linarith only [hd, hr, he]
  exact_mod_cast h

theorem floorJoin_totalOrder {q : ℕ} (hq : 0 < q) {b w : ℝ}
    (hb : 0 ≤ b) (hw : 0 ≤ w) (hmass : b + (q : ℝ) * w = 1) (N : ℕ) :
    floorJoinDataOrder b N + ∑ i, floorJoinRootOrder q hq b w N i = N := by
  have hle := floorJoin_used_le hb hw hmass N
  simp only [floorJoinRootOrder, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Nat.cast_id]
  omega

def floorJoinOrderScheme (q : ℕ) (hq : 0 < q) (b w : ℝ)
    (hb : 0 ≤ b) (hw : 0 ≤ w) (hmass : b + (q : ℝ) * w = 1) : JoinOrderScheme q where
  dataOrder := floorJoinDataOrder b
  rootOrder := floorJoinRootOrder q hq b w
  totalOrder := floorJoin_totalOrder hq hb hw hmass

theorem floorJoin_leftover_le {q : ℕ} {b w : ℝ}
    (hb : 0 ≤ b) (hw : 0 ≤ w) (hmass : b + (q : ℝ) * w = 1) (N : ℕ) :
    N - (floorJoinDataOrder b N + q * floorJoinBaseRootOrder w N) ≤ q + 1 := by
  have hd := (Nat.sub_one_lt_floor (b * N)).le
  have hr := mul_le_mul_of_nonneg_left (Nat.sub_one_lt_floor (w * N)).le
    (Nat.cast_nonneg q : (0 : ℝ) ≤ q)
  have he : b * N + (q : ℝ) * (w * N) = N := by nlinarith only [hmass]
  have h : ((N - (floorJoinDataOrder b N + q * floorJoinBaseRootOrder w N) : ℕ) : ℝ) ≤
      (q : ℝ) + 1 := by
    rw [Nat.cast_sub (floorJoin_used_le hb hw hmass N)]
    simp only [Nat.cast_add, Nat.cast_mul, floorJoinDataOrder, floorJoinBaseRootOrder]
    linarith only [hd, hr, he]
  exact_mod_cast h

theorem floorJoinDataOrder_error {b : ℝ} (hb : 0 ≤ b) (N : ℕ) :
    |(floorJoinDataOrder b N : ℝ) - b * N| ≤ 1 := by
  have hlo := (Nat.sub_one_lt_floor (b * N)).le
  have hhi := Nat.floor_le (mul_nonneg hb (Nat.cast_nonneg N))
  change |(⌊b * (N : ℝ)⌋₊ : ℝ) - b * N| ≤ 1
  exact abs_le.mpr ⟨by linarith only [hlo], by linarith only [hhi]⟩

theorem floorJoinRootOrder_error {q : ℕ} (hq : 0 < q) {b w : ℝ}
    (hb : 0 ≤ b) (hw : 0 ≤ w) (hmass : b + (q : ℝ) * w = 1) (N : ℕ) (i : Fin q) :
    |(floorJoinRootOrder q hq b w N i : ℝ) - w * N| ≤ q + 2 := by
  have hlo := (Nat.sub_one_lt_floor (w * N)).le
  have hhi := Nat.floor_le (mul_nonneg hw (Nat.cast_nonneg N))
  have hleft : ((N - (floorJoinDataOrder b N + q * floorJoinBaseRootOrder w N) : ℕ) : ℝ) ≤
      (q : ℝ) + 1 := by exact_mod_cast floorJoin_leftover_le hb hw hmass N
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hl0 : (0 : ℝ) ≤ (N - (floorJoinDataOrder b N + q * floorJoinBaseRootOrder w N) : ℕ) :=
    Nat.cast_nonneg _
  unfold floorJoinRootOrder
  split_ifs
  · rw [Nat.cast_add]
    change w * N - 1 ≤ (floorJoinBaseRootOrder w N : ℝ) at hlo
    change (floorJoinBaseRootOrder w N : ℝ) ≤ w * N at hhi
    exact abs_le.mpr ⟨by linarith only [hlo, hl0, hq0], by linarith only [hhi, hleft]⟩
  · simp only [add_zero]
    change w * N - 1 ≤ (floorJoinBaseRootOrder w N : ℝ) at hlo
    change (floorJoinBaseRootOrder w N : ℝ) ≤ w * N at hhi
    exact abs_le.mpr ⟨by linarith only [hlo, hq0], by linarith only [hhi, hq0]⟩

theorem tendsto_fraction_of_uniform_rounding_error (a : ℕ → ℕ) (x C : ℝ)
    (herr : ∀ N, |(a N : ℝ) - x * N| ≤ C) :
    Tendsto (fun N => (a N : ℝ) / N) atTop (nhds x) := by
  have hsmall : Tendsto (fun N => |(a N : ℝ) / N - x|) atTop (nhds 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _)
      (g := fun N : ℕ => C / N) ?_ (tendsto_const_div_atTop_nhds_zero_nat C)
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hn : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have he : (a N : ℝ) / N - x = ((a N : ℝ) - x * N) / N := by field_simp
    rw [he, abs_div, abs_of_pos hn]
    exact div_le_div_of_nonneg_right (herr N) hn.le
  have hdiff : Tendsto (fun N => (a N : ℝ) / N - x) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [Real.norm_eq_abs] using hsmall
  simpa only [sub_add_cancel, zero_add] using hdiff.add_const x

theorem tendsto_floorJoinDataOrder_div {b : ℝ} (hb : 0 ≤ b) :
    Tendsto (fun N => (floorJoinDataOrder b N : ℝ) / N) atTop (nhds b) :=
  tendsto_fraction_of_uniform_rounding_error _ b 1 (floorJoinDataOrder_error hb)

theorem tendsto_floorJoinRootOrder_div {q : ℕ} (hq : 0 < q) {b w : ℝ}
    (hb : 0 ≤ b) (hw : 0 ≤ w) (hmass : b + (q : ℝ) * w = 1) (i : Fin q) :
    Tendsto (fun N => (floorJoinRootOrder q hq b w N i : ℝ) / N) atTop (nhds w) :=
  tendsto_fraction_of_uniform_rounding_error _ w (q + 2)
    (fun N => floorJoinRootOrder_error hq hb hw hmass N i)

end SingletonTransfer.KGraph
