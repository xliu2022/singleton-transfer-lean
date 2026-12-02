module

public import SingletonTransfer.Palette.CompletionDegree
public import SingletonTransfer.Palette.CoordinateDegreeRationalApproximation

/-! Simultaneous all-input completion bounds under rational uniform approximation. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Palette

open Filter WeightedKernel TestSystem
open scoped BigOperators Topology

universe u
attribute [local instance] Classical.propDecidable
variable {k : ℕ} {V : Type u} [Fintype V]

theorem continuous_completionMass (P : Palette k V) (f : Fin k)
    (x : OtherPositions f → V) : Continuous (fun w => mass w (P.completionSet f x)) := by
  exact continuous_finsetSum _ (fun v _ => continuous_apply v)

theorem eventually_floorColorCounts_large {w : V → ℝ} (hw : IsProbabilityWeight w) (N : ℕ) :
    ∀ᶠ m : ℕ in atTop, N ≤ ∑ x, floorColorCounts w m x := by
  have h := (tendsto_sum_floorColorCounts_div hw).eventually
    (Ioi_mem_nhds (by norm_num : (1/2 : ℝ) < 1))
  filter_upwards [h,eventually_ge_atTop (2*N+1)] with m hm hsize
  have hmpos : 0 < m := by omega
  have hmr : (2*(N : ℝ)+1) ≤ m := by exact_mod_cast hsize
  have hgt := (lt_div_iff₀ (Nat.cast_pos.mpr hmpos)).mp hm
  exact_mod_cast (show (N : ℝ) ≤ (∑ x, floorColorCounts w m x : ℕ) by linarith only [hmr,hgt])

theorem eventually_completionDegree_floor_approx (P : Palette k V)
    {w : V → ℝ} (hw : IsProbabilityWeight w) {d : ℝ}
    (hd : P.CompletionDegreeAtLeast w d) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, P.CompletionDegreeAtLeast (normalizedFloorWeight w m) (d-ε) := by
  have hgood : ∀ᶠ m : ℕ in atTop, ∀ (f : Fin k) (x : OtherPositions f → V),
      mass w (P.completionSet f x)-ε <
        mass (normalizedFloorWeight w m) (P.completionSet f x) := by
    apply eventually_all.mpr
    intro f
    apply eventually_all.mpr
    intro x
    exact ((continuous_completionMass P f x).continuousAt.tendsto.comp
      (tendsto_normalizedFloorWeight hw)).eventually (Ioi_mem_nhds (sub_lt_self _ hε))
  filter_upwards [hgood] with m hm
  exact fun f x => (sub_le_sub_right (hd f x) ε).trans (hm f x).le

end SingletonTransfer.Palette
