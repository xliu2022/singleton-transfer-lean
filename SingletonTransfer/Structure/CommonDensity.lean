module

public import SingletonTransfer.Transforms.BernsteinCollision
public import Mathlib.Analysis.SpecificLimits.Basic

/-! The common transformed densities in Section 6 approach one from below. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure

open Filter
open scoped Topology

theorem one_sub_collision_le_phi (q k : ℕ) (hq : 0 < q) (hk : 0 < k) (a : ℝ) :
    1 - (k.choose 2 : ℝ) / q ≤ phi q k a := by
  have hb := bernstein_ge_one_sub_collision q k hq (s := 1) (by norm_num)
  have hp := phiObjective_le_phi q k a (s := 1) (by norm_num)
  simp only [phiObjective, sub_self, zero_pow (by omega : k ≠ 0), mul_zero, sub_zero] at hp
  simpa only [one_pow, mul_one] using hb.trans hp

theorem tendsto_phi_roots_atTop (k : ℕ) (hk : 0 < k) {a : ℝ} (ha : a ≤ 1) :
    Tendsto (fun q : ℕ => phi q k a) atTop (nhds 1) := by
  have hlow : Tendsto (fun q : ℕ => 1 - (k.choose 2 : ℝ) / q) atTop (nhds 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub
      (tendsto_const_div_atTop_nhds_zero_nat (k.choose 2 : ℝ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop 1] with q hq
    exact one_sub_collision_le_phi q k (by omega) hk a
  · filter_upwards [eventually_ge_atTop 1] with q hq
    exact phi_le_one q k (by omega) ha

/-- The root parameter can simultaneously exceed any prescribed finite bound
and put the common transformed density in `(1-ε,1)`. -/
theorem exists_large_root_common_density (k Q : ℕ) (hk : 2 ≤ k)
    {a ε : ℝ} (ha : a < 1) (hε : 0 < ε) :
    ∃ q ≥ Q, 0 < q ∧ 1 - ε < phi q k a ∧ phi q k a < 1 := by
  have hnear := (tendsto_phi_roots_atTop k (by omega) ha.le).eventually
    (eventually_gt_nhds (by linarith : 1 - ε < 1))
  obtain ⟨q, hQ, hq, hclose⟩ :=
    ((eventually_ge_atTop Q).and ((eventually_ge_atTop 1).and hnear)).exists
  exact ⟨q, hQ, by omega, hclose, phi_lt_one q k (by omega) hk ha⟩

end SingletonTransfer.Structure
