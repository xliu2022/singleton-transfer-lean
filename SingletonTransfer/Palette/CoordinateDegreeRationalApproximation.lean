module

public import SingletonTransfer.Palette.CoordinateDegreeCloning
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Rational approximation on the actual positive support

Normalized natural floor counts converge to any finite probability weight.
Zero-weight colors retain zero multiplicity. Since each individual degree
is a polynomial, all coordinate degrees converge simultaneously. Thus a
uniform full clone approximates every supported degree lower bound.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Palette

open Filter
open scoped BigOperators Topology

universe u
variable {k : ℕ} {V : Type u} [Fintype V]

attribute [local instance] Classical.propDecidable

def floorColorCounts (w : V → ℝ) (m : ℕ) (x : V) : ℕ := ⌊w x * (m : ℝ)⌋₊

def normalizedFloorWeight (w : V → ℝ) (m : ℕ) (x : V) : ℝ :=
  (floorColorCounts w m x : ℝ) / (∑ y, floorColorCounts w m y : ℕ)

omit [Fintype V] in
theorem tendsto_floorColorCounts_div {w : V → ℝ} (hw : ∀ x, 0 ≤ w x) (x : V) :
    Tendsto (fun m : ℕ => (floorColorCounts w m x : ℝ) / (m : ℝ)) atTop (𝓝 (w x)) :=
  (tendsto_nat_floor_mul_div_atTop (hw x)).comp tendsto_natCast_atTop_atTop

theorem tendsto_sum_floorColorCounts_div {w : V → ℝ} (hw : IsProbabilityWeight w) :
    Tendsto (fun m : ℕ => (∑ x, floorColorCounts w m x : ℕ) / (m : ℝ))
      atTop (𝓝 1) := by
  have h := tendsto_finsetSum Finset.univ (fun x _ => tendsto_floorColorCounts_div hw.1 x)
  simpa only [← Finset.sum_div, ← Nat.cast_sum, hw.2] using h

theorem tendsto_normalizedFloorWeight {w : V → ℝ} (hw : IsProbabilityWeight w) :
    Tendsto (normalizedFloorWeight w) atTop (𝓝 w) := by
  apply tendsto_pi_nhds.mpr
  intro x
  have h := (tendsto_floorColorCounts_div hw.1 x).div
    (tendsto_sum_floorColorCounts_div hw) (by norm_num : (1 : ℝ) ≠ 0)
  simp only [div_one] at h
  apply h.congr'
  filter_upwards [eventually_ne_atTop (0 : ℕ)] with m hm
  exact div_div_div_cancel_right₀ (Nat.cast_ne_zero.mpr hm) _ _

theorem eventually_floorColorCounts_pos {w : V → ℝ} (hw : IsProbabilityWeight w) :
    ∀ᶠ m : ℕ in atTop, 0 < ∑ x, floorColorCounts w m x := by
  have h := (tendsto_sum_floorColorCounts_div hw).eventually
    (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [h] with m hm
  apply Nat.pos_of_ne_zero
  intro hz
  simp only [hz, Nat.cast_zero, zero_div, lt_self_iff_false] at hm

omit [Fintype V] in
theorem floorColorCounts_zero_of_zero {w : V → ℝ} {x : V}
    (hx : w x = 0) (m : ℕ) : floorColorCounts w m x = 0 := by
  simp only [floorColorCounts, hx, zero_mul, Nat.floor_zero]

/-- One denominator preserves a prescribed lower degree bound to any
positive error, and gives no copies to colors outside the original support. -/
theorem exists_counts_coordinateDegree_approx (P : Palette k V)
    {w : V → ℝ} (hw : IsProbabilityWeight w) {d : ℝ}
    (hd : P.CoordinateDegreeAtLeast w d) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : V → ℕ, 0 < ∑ x, n x ∧ (∀ x, w x = 0 → n x = 0) ∧
      P.CoordinateDegreeAtLeast (fun x => (n x : ℝ) / (∑ y, n y : ℕ)) (d - ε) := by
  have hlim (s : Fin k) (x : V) :
      Tendsto (fun m => conditionalDegree P (normalizedFloorWeight w m) s x)
        atTop (𝓝 (conditionalDegree P w s x)) :=
    (continuous_conditionalDegree P s x).continuousAt.tendsto.comp
      (tendsto_normalizedFloorWeight hw)
  have hgood : ∀ᶠ m : ℕ in atTop, ∀ (s : Fin k) (x : V),
      conditionalDegree P w s x - ε <
        conditionalDegree P (normalizedFloorWeight w m) s x := by
    apply eventually_all.mpr
    intro s
    apply eventually_all.mpr
    intro x
    exact (hlim s x).eventually (Ioi_mem_nhds (sub_lt_self _ hε))
  obtain ⟨m, hm, hdeg⟩ := ((eventually_floorColorCounts_pos hw).and hgood).exists
  refine ⟨floorColorCounts w m, hm, fun x hx => floorColorCounts_zero_of_zero hx m, ?_⟩
  intro s x hx
  have hxw : 0 < w x := by
    by_contra hnot
    have hz : w x = 0 := (le_of_not_gt hnot).antisymm (hw.1 x)
    simp only [floorColorCounts_zero_of_zero hz, Nat.cast_zero, zero_div,
      lt_self_iff_false] at hx
  exact (sub_le_sub_right (hd s x hxw) ε).trans (hdeg s x).le

/-- The approximating rational weighting is realized by an actual finite
uniform clone. Projection maps every retained tuple to the original one. -/
theorem exists_uniformCountsClone_coordinateDegree_approx (P : Palette (k + 1) V)
    {w : V → ℝ} (hw : IsProbabilityWeight w) {d : ℝ}
    (hd : P.CoordinateDegreeAtLeast w d) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : V → ℕ, 0 < ∑ x, n x ∧ (∀ x, w x = 0 → n x = 0) ∧
      IsProbabilityWeight (uniformCountsWeight n) ∧
      (P.clone Sigma.fst).CoordinateDegreeAtLeast (uniformCountsWeight n) (d - ε) := by
  obtain ⟨n, hn, hzero, hdegree⟩ := exists_counts_coordinateDegree_approx P hw hd hε
  exact ⟨n, hn, hzero, isProbabilityWeight_uniformCountsWeight n hn,
    CoordinateDegreeAtLeast.uniformCountsClone n P hdegree⟩

end SingletonTransfer.Palette
