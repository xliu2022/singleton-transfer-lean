module

public import SingletonTransfer.Structure.JoinReverseEdit
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Rounding the prescribed finite join orders

The data order is unchanged; each of the `q` root classes has
`floor((w/b)*n)` vertices.  The order error is bounded by `q`, and both
the data fraction and every root fraction converge to the prescribed
positive masses.  All statements apply to arbitrary orders tending to
infinity.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.KGraph

open Filter
open scoped Topology

def roundedRootSize (w b : ℝ) (n : ℕ) : ℕ := ⌊(w / b) * n⌋₊

def roundedJoinOrder (q : ℕ) (w b : ℝ) (n : ℕ) : ℕ :=
  n + q * roundedRootSize w b n

theorem roundedRootSize_eq_paper (w b : ℝ) (n : ℕ) :
    roundedRootSize w b n = ⌊w * n / b⌋₊ := by
  unfold roundedRootSize
  congr 1
  ring

theorem roundedJoinOrder_error (q n : ℕ) {w b : ℝ} (hw : 0 ≤ w) (hb : 0 < b)
    (hmass : b + (q : ℝ) * w = 1) :
    |(roundedJoinOrder q w b n : ℝ) - (n : ℝ) / b| ≤ q := by
  have hlo := (Nat.sub_one_lt_floor ((w / b) * n)).le
  have hhi := Nat.floor_le (mul_nonneg (div_nonneg hw hb.le) (Nat.cast_nonneg n))
  have he : (n : ℝ) / b = n + (q : ℝ) * ((w / b) * n) := by
    field_simp
    nlinarith [hmass]
  rw [he]
  simp only [roundedJoinOrder, Nat.cast_add, Nat.cast_mul]
  apply abs_le.mpr
  constructor
  · have := mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg q : (0 : ℝ) ≤ q)
    dsimp [roundedRootSize]
    nlinarith
  · have := mul_le_mul_of_nonneg_left hhi (Nat.cast_nonneg q : (0 : ℝ) ≤ q)
    dsimp [roundedRootSize]
    nlinarith [show (0 : ℝ) ≤ q from Nat.cast_nonneg q]

theorem tendsto_roundedJoinOrder (q : ℕ) (w b : ℝ) {n : ℕ → ℕ}
    (hn : Tendsto n atTop atTop) :
    Tendsto (fun j => roundedJoinOrder q w b (n j)) atTop atTop := by
  apply tendsto_atTop_mono (fun j => ?_) hn
  exact Nat.le_add_right _ _

theorem tendsto_roundedRootSize {w b : ℝ} (hw : 0 < w) (hb : 0 < b)
    {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) :
    Tendsto (fun j => roundedRootSize w b (n j)) atTop atTop :=
  (tendsto_nat_floor_mul_atTop (w / b) (div_pos hw hb)).comp hn

theorem tendsto_roundedRootSize_div_data {w b : ℝ} (hw : 0 ≤ w) (hb : 0 < b)
    {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) :
    Tendsto (fun j => (roundedRootSize w b (n j) : ℝ) / n j) atTop (nhds (w / b)) :=
  (tendsto_nat_floor_mul_div_atTop (div_nonneg hw hb.le)).comp
    (tendsto_natCast_atTop_atTop.comp hn)

theorem tendsto_roundedJoinOrder_div_data (q : ℕ) {w b : ℝ} (hw : 0 ≤ w) (hb : 0 < b)
    (hmass : b + (q : ℝ) * w = 1) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) :
    Tendsto (fun j => (roundedJoinOrder q w b (n j) : ℝ) / n j) atTop (nhds (1 / b)) := by
  have hone : Tendsto (fun j => (n j : ℝ) / n j) atTop (nhds (1 : ℝ)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hn.eventually (eventually_ge_atTop 1)] with j hj
    exact (div_self (Nat.cast_ne_zero.mpr (by omega : n j ≠ 0))).symm
  have h := hone.add ((tendsto_roundedRootSize_div_data hw hb hn).const_mul (q : ℝ))
  have he : 1 + (q : ℝ) * (w / b) = 1 / b := by
    field_simp
    linarith only [hmass]
  simpa only [roundedJoinOrder, Nat.cast_add, Nat.cast_mul, add_div, mul_div_assoc, he] using h

theorem tendsto_data_div_roundedJoinOrder (q : ℕ) {w b : ℝ} (hw : 0 ≤ w) (hb : 0 < b)
    (hmass : b + (q : ℝ) * w = 1) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) :
    Tendsto (fun j => (n j : ℝ) / roundedJoinOrder q w b (n j)) atTop (nhds b) := by
  simpa only [inv_div, div_one] using
    (tendsto_roundedJoinOrder_div_data q hw hb hmass hn).inv₀ (one_div_ne_zero hb.ne')

theorem tendsto_root_div_roundedJoinOrder (q : ℕ) {w b : ℝ} (hw : 0 ≤ w) (hb : 0 < b)
    (hmass : b + (q : ℝ) * w = 1) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) :
    Tendsto (fun j => (roundedRootSize w b (n j) : ℝ) /
      roundedJoinOrder q w b (n j)) atTop (nhds w) := by
  have h := (tendsto_roundedRootSize_div_data hw hb hn).mul
    (tendsto_data_div_roundedJoinOrder q hw hb hmass hn)
  have he : (w / b) * b = w := div_mul_cancel₀ w hb.ne'
  rw [he] at h
  apply h.congr'
  filter_upwards [hn.eventually (eventually_ge_atTop 1)] with j hj
  have hn0 : (n j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

theorem tendsto_rootRow_div_roundedJoinOrder (q : ℕ) {w b : ℝ} (hw : 0 < w) (hb : 0 < b)
    (hmass : b + (q : ℝ) * w = 1) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) :
    Tendsto (fun j => ((roundedRootSize w b (n j) - 1 : ℕ) : ℝ) /
      roundedJoinOrder q w b (n j)) atTop (nhds w) := by
  have hz : Tendsto (fun j => (1 : ℝ) / roundedJoinOrder q w b (n j)) atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat.comp (tendsto_roundedJoinOrder q w b hn)
  have h := (tendsto_root_div_roundedJoinOrder q hw.le hb hmass hn).sub hz
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [(tendsto_roundedRootSize hw hb hn).eventually (eventually_ge_atTop 1)] with j hj
  rw [Nat.cast_sub hj, Nat.cast_one, sub_div]

end SingletonTransfer.KGraph
