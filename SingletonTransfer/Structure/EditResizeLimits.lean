module

public import SingletonTransfer.Structure.EditResize
public import Mathlib.Topology.Order.Basic

/-!
# Resizing by a vanishing fraction preserves near extremality

The finite construction deletes the excess vertices or adds isolated ones.
When the two orders have ratio tending to one, the exact incidence bound
proves convergence to the same edge density.  Hom-free data remain hom-free.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.KGraph

open Filter
open scoped Topology

theorem nat_sub_fraction_le_abs (n m : ℕ) (hn : 0 < n) :
    ((n - m : ℕ) : ℝ) / n ≤ |1 - (m : ℝ) / n| := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  by_cases h : m ≤ n
  · rw [Nat.cast_sub h, sub_div, div_self hn0]
    exact le_abs_self _
  · rw [Nat.sub_eq_zero_of_le (by omega : n ≤ m), Nat.cast_zero, zero_div]
    exact abs_nonneg _

theorem tendsto_uniformValue_resizeGraph {k : ℕ} (hk : 0 < k)
    {n m : ℕ → ℕ} (hn : Tendsto n atTop atTop) (hm : Tendsto m atTop atTop)
    (hratio : Tendsto (fun j => (m j : ℝ) / n j) atTop (nhds 1))
    (G : (j : ℕ) → KGraph k (Fin (n j))) {a : ℝ}
    (hG : Tendsto (fun j => (G j).uniformValue) atTop (nhds a)) :
    Tendsto (fun j => (resizeGraph (G j) (m j)).uniformValue) atTop (nhds a) := by
  let gap (j : ℕ) := (G j).uniformValue -
    ((m j : ℝ) / n j) ^ k * (resizeGraph (G j) (m j)).uniformValue
  have herr : Tendsto (fun j => (k : ℝ) * |1 - (m j : ℝ) / n j|) atTop (nhds 0) := by
    have hone : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (nhds 1) := tendsto_const_nhds
    simpa only [sub_self, abs_zero, mul_zero] using
      (hone.sub hratio).abs.const_mul (k : ℝ)
  have hbounds : ∀ᶠ j in atTop,
      0 ≤ gap j ∧ gap j ≤ (k : ℝ) * |1 - (m j : ℝ) / n j| := by
    filter_upwards [hn.eventually (eventually_ge_atTop 1),
      hm.eventually (eventually_ge_atTop 1)] with j hnj hmj
    have hb := uniformValue_resize_gap_bounds (m := m j) (G j) (by omega) (by omega) hk
    refine ⟨hb.1, hb.2.trans ?_⟩
    have h := mul_le_mul_of_nonneg_left (nat_sub_fraction_le_abs (n j) (m j) (by omega))
      (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
    convert h using 1
    ring
  have hgap : Tendsto gap atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds herr
      (hbounds.mono fun _ h => h.1) (hbounds.mono fun _ h => h.2)
  have hprod : Tendsto (fun j => ((m j : ℝ) / n j) ^ k *
      (resizeGraph (G j) (m j)).uniformValue) atTop (nhds a) := by
    simpa only [gap, sub_sub_cancel, sub_zero] using hG.sub hgap
  have hquot := hprod.div (hratio.pow k) (by simp : (1 : ℝ) ^ k ≠ 0)
  simp only [one_pow, div_one] at hquot
  apply hquot.congr'
  filter_upwards [hn.eventually (eventually_ge_atTop 1),
    hm.eventually (eventually_ge_atTop 1)] with j hnj hmj
  have hratio0 : ((m j : ℝ) / n j) ^ k ≠ 0 := pow_ne_zero _
    (div_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega)))
  exact mul_div_cancel_left₀ _ hratio0

universe u v
variable {k : ℕ} {ι : Type u} {C : ι → Type v}
  [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]

omit [∀ i, Fintype (C i)] in
theorem homFreeFamily_resizeGraph (F : ∀ i, KGraph k (C i))
    (hF : ∀ i, (F i).edges.Nonempty) (hk : 0 < k) {n m : ℕ}
    (G : KGraph k (Fin n)) (hG : HomFreeFamily F G) : HomFreeFamily F (resizeGraph G m) :=
  fun i => homFree_resizeGraph_all_orders G hk (F i) (hF i) (hG i)

omit [∀ i, Fintype (C i)] in
/-- The data-order adjustment required in the finite stability transfer. -/
theorem nearExtremal_resizeGraph_of_homFree
    (F : ∀ i, KGraph k (C i)) (hF : ∀ i, (F i).edges.Nonempty) (hk : 0 < k)
    {n m : ℕ → ℕ} {G : (j : ℕ) → KGraph k (Fin (n j))}
    (hG : NearExtremal F n G) (hhom : ∀ j, HomFreeFamily F (G j))
    (hm : Tendsto m atTop atTop)
    (hratio : Tendsto (fun j => (m j : ℝ) / n j) atTop (nhds 1)) :
    NearExtremal F m (fun j => resizeGraph (G j) (m j)) :=
  ⟨hm, fun j => (homFreeFamily_resizeGraph F hF hk (G j) (hhom j)).free,
    tendsto_uniformValue_resizeGraph hk hG.1 hm hratio G hG.2.2⟩

end SingletonTransfer.KGraph
