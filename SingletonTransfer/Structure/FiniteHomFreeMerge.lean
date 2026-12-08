module

public import SingletonTransfer.Structure.FiniteMergeEnergy
public import SingletonTransfer.Palette.CoordinateDegreeCloning
public import SingletonTransfer.Palette.CoordinateDegreeCapacity
public import SingletonTransfer.Weighted.AlignedSampling
public import SingletonTransfer.Density.OrdinaryLower

/-!
# Random two-vertex cloning inside the homomorphism-free class

The mass merges of `FiniteMergeEnergy` are realized by actual finite graph
clones on the original vertex type.  Each outcome projects to the original
graph, hence preserves every forbidden homomorphism.  Its weighted density
is bounded by the actual ordinary Turán density, and the two-outcome law
preserves the expected nonnegative density deficit exactly.

These one-step identities do not assert an edit approximation or a terminal
root partition.  They supply finite quantities for a possible iterated
symmetrization argument without using a limit representation theorem.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Palette.FiniteMerge

open scoped BigOperators
attribute [local instance] Classical.propDecidable

universe u
variable {k : ℕ} {V : Type u} [Fintype V] [DecidableEq V]

def mergeMap (u v : V) (x : V) : V := if x = v then u else x

theorem pushWeight_mergeMap (w : V → ℝ) {u v : V} (huv : u ≠ v) :
    pushWeight (mergeMap u v) w = mergeWeight w u v := by
  funext z
  have he : pushWeight (mergeMap u v) w z =
      ∑ x, if mergeMap u v x = z then w x else 0 := by
    simp only [pushWeight, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : mergeMap u v x = z <;> simp [hx]
  rw [he, ← Finset.add_sum_erase Finset.univ
    (fun x => if mergeMap u v x = z then w x else 0) (Finset.mem_univ v)]
  have hs : (∑ x ∈ Finset.univ.erase v, if mergeMap u v x = z then w x else 0) =
      ∑ x ∈ Finset.univ.erase v, if x = z then w x else 0 := by
    apply Finset.sum_congr rfl
    intro x hx
    simp only [mergeMap, ite_eq_right (Finset.mem_erase.mp hx).1]
  rw [hs]
  by_cases hzu : z = u
  · subst z
    simp [mergeMap, mergeWeight, huv]
    ring
  by_cases hzv : z = v
  · subst z
    simp [mergeMap, mergeWeight, huv, huv.symm]
  · simp [mergeMap, mergeWeight, hzu, Ne.symm hzu, hzv]

omit [DecidableEq V] in
/-- Pullback and aggregation identify the actual degree energy exactly. -/
theorem rowSquareEnergy_clone (P : Palette (k + 1) V) (f : V → V)
    (w : V → ℝ) (s : Fin (k + 1)) :
    rowSquareEnergy (P.clone f) w s = rowSquareEnergy P (pushWeight f w) s := by
  simp only [rowSquareEnergy, conditionalDegree_clone]
  exact (WeightedKernel.mean_pushWeight f w
    (fun x => (conditionalDegree P (pushWeight f w) s x)^2)).symm

/-- The two genuine outcome probabilities, indexed by whether `u` is kept. -/
def choiceWeight (w : V → ℝ) (u v : V) (keepLeft : Bool) : ℝ :=
  if keepLeft then w u / (w u + w v) else w v / (w u + w v)

omit [Fintype V] [DecidableEq V] in
theorem choiceWeight_isProbability {w : V → ℝ} (hw : ∀ x, 0 ≤ w x)
    {u v : V} (hc : 0 < w u + w v) : IsProbabilityWeight (choiceWeight w u v) := by
  constructor
  · intro z
    cases z <;> exact div_nonneg (hw _) hc.le
  · simp only [choiceWeight, Bool.false_eq_true, ↓reduceIte,
      Fintype.sum_bool]
    field_simp

omit [DecidableEq V] in
theorem rowSquareEnergy_nonneg (P : Palette k V) {w : V → ℝ}
    (hw : ∀ x, 0 ≤ w x) (s : Fin k) : 0 ≤ rowSquareEnergy P w s :=
  Finset.sum_nonneg fun x _ => mul_nonneg (hw x) (sq_nonneg _)

omit [DecidableEq V] in
theorem rowSquareEnergy_le_one (P : Palette k V) {w : V → ℝ}
    (hw : IsProbabilityWeight w) (s : Fin k) : rowSquareEnergy P w s ≤ 1 := by
  calc
    _ ≤ ∑ x, w x := by
      apply Finset.sum_le_sum
      intro x _
      have h0 := conditionalDegree_nonneg P hw.1 s x
      have h1 := conditionalDegree_le_one_of_probabilityWeight P hw s x
      exact (mul_le_mul_of_nonneg_left (by nlinarith : (conditionalDegree P w s x)^2 ≤ 1)
        (hw.1 x)).trans_eq (mul_one _)
    _ = 1 := hw.2

end SingletonTransfer.Palette.FiniteMerge

namespace SingletonTransfer.KGraph.FiniteMerge

open scoped BigOperators
open Palette
open Palette.FiniteMerge
attribute [local instance] Classical.propDecidable

universe u v z
variable {k : ℕ} {V : Type u} [Fintype V] [DecidableEq V]

/-- Clone `v` into a second copy of `u`, preserving the original vertex set. -/
def cloneToward (G : KGraph k V) (u v : V) : KGraph k V := G.clone (mergeMap u v)

def outcome (G : KGraph k V) (u v : V) (keepLeft : Bool) : KGraph k V :=
  if keepLeft then cloneToward G u v else cloneToward G v u

theorem weightedValue_cloneToward (G : KGraph k V) (w : V → ℝ)
    {u v : V} (huv : u ≠ v) :
    weightedValue (cloneToward G u v).toPalette w =
      weightedValue G.toPalette (mergeWeight w u v) := by
  rw [cloneToward, toPalette_clone, weightedValue_clone, pushWeight_mergeMap w huv]

theorem rowSquareEnergy_cloneToward (G : KGraph (k + 1) V) (w : V → ℝ)
    {u v : V} (huv : u ≠ v) (s : Fin (k + 1)) :
    rowSquareEnergy (cloneToward G u v).toPalette w s =
      rowSquareEnergy G.toPalette (mergeWeight w u v) s := by
  rw [cloneToward, toPalette_clone, rowSquareEnergy_clone, pushWeight_mergeMap w huv]

theorem conditionalDegree_cloneToward (G : KGraph (k + 1) V) (w : V → ℝ)
    {u v : V} (huv : u ≠ v) (s : Fin (k + 1)) (x : V) :
    conditionalDegree (cloneToward G u v).toPalette w s x =
      conditionalDegree G.toPalette (mergeWeight w u v) s (mergeMap u v x) := by
  rw [cloneToward, toPalette_clone, conditionalDegree_clone, pushWeight_mergeMap w huv]

/-- The retained original endpoint has a genuine drift: its expected degree
is the mass-weighted average of the two old endpoint degrees. -/
theorem expected_endpoint_degree_outcome (G : KGraph (k + 1) V) (w : V → ℝ)
    {u v : V} (huv : u ≠ v) (hzero : UncoveredPair G.toPalette u v)
    (s : Fin (k + 1)) :
    (∑ z, choiceWeight w u v z * conditionalDegree (outcome G u v z).toPalette w s u) =
      w u / (w u + w v) * conditionalDegree G.toPalette w s u +
        w v / (w u + w v) * conditionalDegree G.toPalette w s v := by
  simp only [Fintype.sum_bool, choiceWeight, outcome, Bool.false_eq_true, ↓reduceIte,
    conditionalDegree_cloneToward G w huv, conditionalDegree_cloneToward G w huv.symm,
    mergeMap, ite_eq_right huv]
  rw [conditionalDegree_merge_left G.toPalette G.toPalette_rainbow hzero,
    conditionalDegree_merge_left G.toPalette G.toPalette_rainbow hzero.symm]

/-- Exact endpoint drift, showing why the degree process at each original
vertex cannot simply be treated as a martingale in an iterated argument. -/
theorem endpoint_degree_drift (G : KGraph (k + 1) V) (w : V → ℝ)
    {u v : V} (huv : u ≠ v) (hzero : UncoveredPair G.toPalette u v)
    (hc : w u + w v ≠ 0) (s : Fin (k + 1)) :
    (∑ z, choiceWeight w u v z * conditionalDegree (outcome G u v z).toPalette w s u) -
        conditionalDegree G.toPalette w s u =
      w v / (w u + w v) *
        (conditionalDegree G.toPalette w s v - conditionalDegree G.toPalette w s u) := by
  rw [expected_endpoint_degree_outcome G w huv hzero]
  field_simp
  ring

theorem expected_density_outcome (G : KGraph k V) (w : V → ℝ)
    {u v : V} (huv : u ≠ v) (hzero : UncoveredPair G.toPalette u v)
    (hc : w u + w v ≠ 0) :
    (∑ z, choiceWeight w u v z * weightedValue (outcome G u v z).toPalette w) =
      weightedValue G.toPalette w := by
  simp only [Fintype.sum_bool, choiceWeight, outcome, Bool.false_eq_true, ↓reduceIte,
    weightedValue_cloneToward G w huv,
    weightedValue_cloneToward G w huv.symm]
  exact expected_density_merge G.toPalette G.toPalette_rainbow w huv hzero hc

theorem expected_energy_outcome (G : KGraph (k + 1) V) (w : V → ℝ)
    {u v : V} (huv : u ≠ v) (hzero : UncoveredPair G.toPalette u v)
    (hc : w u + w v ≠ 0) (s : Fin (k + 1)) :
    (∑ z, choiceWeight w u v z * rowSquareEnergy (outcome G u v z).toPalette w s) =
      rowSquareEnergy G.toPalette w s +
        w u * w v / (w u + w v)^2 * mergeRowSpread G.toPalette w s u v := by
  simp only [Fintype.sum_bool, choiceWeight, outcome, Bool.false_eq_true, ↓reduceIte,
    rowSquareEnergy_cloneToward G w huv,
    rowSquareEnergy_cloneToward G w huv.symm]
  exact expected_rowSquareEnergy_merge G.toPalette G.toPalette_rainbow w huv hzero hc s

variable {ι : Type v} {C : ι → Type z}

theorem homFree_cloneToward {F : ∀ i, KGraph k (C i)} {G : KGraph k V}
    (hG : HomFreeFamily F G) (u v : V) : HomFreeFamily F (cloneToward G u v) :=
  fun i => (hG i).precomp (G.cloneProjection (mergeMap u v))

theorem homFree_outcome {F : ∀ i, KGraph k (C i)} {G : KGraph k V}
    (hG : HomFreeFamily F G) (u v : V) (z : Bool) : HomFreeFamily F (outcome G u v z) := by
  cases z <;> exact homFree_cloneToward hG _ _

theorem density_deficit_nonneg {F : ∀ i, KGraph k (C i)}
    (hF : ∀ i, (F i).edges.Nonempty) {G : KGraph k V} (hG : HomFreeFamily F G)
    {w : V → ℝ} (hw : IsProbabilityWeight w) :
    0 ≤ OrdinaryDensity.density F - weightedValue G.toPalette w :=
  sub_nonneg.mpr ((weightedValue_le_lagrangian _ hw).trans
    (OrdinaryDensity.lagrangian_le_density_of_homFree hF G hG))

/-- The deficit is nonnegative for each actual homomorphism-free outcome. -/
theorem outcome_deficit_nonneg {F : ∀ i, KGraph k (C i)}
    (hF : ∀ i, (F i).edges.Nonempty) {G : KGraph k V} (hG : HomFreeFamily F G)
    {w : V → ℝ} (hw : IsProbabilityWeight w) (u v : V) (z : Bool) :
    0 ≤ OrdinaryDensity.density F - weightedValue (outcome G u v z).toPalette w :=
  density_deficit_nonneg hF (homFree_outcome hG u v z) hw

/-- Near-extremal expected deficit is unchanged by the genuine clone step. -/
theorem expected_density_deficit_outcome (F : ∀ i, KGraph k (C i))
    (G : KGraph k V) {w : V → ℝ} (hw : IsProbabilityWeight w)
    {u v : V} (huv : u ≠ v) (hzero : UncoveredPair G.toPalette u v)
    (hc : 0 < w u + w v) :
    (∑ z, choiceWeight w u v z *
      (OrdinaryDensity.density F - weightedValue (outcome G u v z).toPalette w)) =
      OrdinaryDensity.density F - weightedValue G.toPalette w := by
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [(choiceWeight_isProbability hw.1 hc).2, one_mul,
    expected_density_outcome G w huv hzero hc.ne']

/-- The actual probability of outcomes with deficit at least `ε` is at
most the original deficit divided by `ε`. -/
theorem bad_outcome_mass_le_deficit_div {F : ∀ i, KGraph k (C i)}
    (hF : ∀ i, (F i).edges.Nonempty) {G : KGraph k V} (hG : HomFreeFamily F G)
    {w : V → ℝ} (hw : IsProbabilityWeight w)
    {u v : V} (huv : u ≠ v) (hzero : UncoveredPair G.toPalette u v)
    (hc : 0 < w u + w v) {ε : ℝ} (hε : 0 < ε) :
    (∑ z : Bool, if ε ≤ OrdinaryDensity.density F -
        weightedValue (outcome G u v z).toPalette w then choiceWeight w u v z else 0) ≤
      (OrdinaryDensity.density F - weightedValue G.toPalette w) / ε := by
  apply (le_div_iff₀ hε).mpr
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ z : Bool, choiceWeight w u v z *
        (OrdinaryDensity.density F - weightedValue (outcome G u v z).toPalette w) := by
      apply Finset.sum_le_sum
      intro z _
      have hwz := (choiceWeight_isProbability hw.1 hc).1 z
      by_cases hz : ε ≤ OrdinaryDensity.density F -
          weightedValue (outcome G u v z).toPalette w
      · simp only [ite_eq_left hz]
        exact mul_le_mul_of_nonneg_left hz hwz
      · simp only [ite_eq_right hz, zero_mul]
        exact mul_nonneg hwz (outcome_deficit_nonneg hF hG hw u v z)
    _ = _ := expected_density_deficit_outcome F G hw huv hzero hc

/-- The row increment is nonnegative and is paid for by the remaining
bounded row-energy budget. -/
theorem energy_increment_bounds (G : KGraph (k + 1) V)
    {w : V → ℝ} (hw : IsProbabilityWeight w)
    {u v : V} (huv : u ≠ v) (hzero : UncoveredPair G.toPalette u v)
    (hc : 0 < w u + w v) (s : Fin (k + 1)) :
    0 ≤ w u * w v / (w u + w v)^2 * mergeRowSpread G.toPalette w s u v ∧
      w u * w v / (w u + w v)^2 * mergeRowSpread G.toPalette w s u v ≤
        1 - rowSquareEnergy G.toPalette w s := by
  constructor
  · exact mul_nonneg (div_nonneg (mul_nonneg (hw.1 u) (hw.1 v)) (sq_nonneg _))
      (mergeRowSpread_nonneg G.toPalette hw.1 s u v)
  · have hbound : (∑ z, choiceWeight w u v z *
        rowSquareEnergy (outcome G u v z).toPalette w s) ≤ 1 := by
      calc
        _ ≤ ∑ z, choiceWeight w u v z := by
          apply Finset.sum_le_sum
          intro z _
          exact (mul_le_mul_of_nonneg_left
            (rowSquareEnergy_le_one (outcome G u v z).toPalette hw s)
            ((choiceWeight_isProbability hw.1 hc).1 z)).trans_eq (mul_one _)
        _ = 1 := (choiceWeight_isProbability hw.1 hc).2
    rw [expected_energy_outcome G w huv hzero hc.ne' s] at hbound
    linarith only [hbound]

end SingletonTransfer.KGraph.FiniteMerge
