module

public import SingletonTransfer.Structure.HypergraphonConditionalPair
public import SingletonTransfer.Constructions.RootPalette
public import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# The genuine measurable join of a hypergraphon

A vertex is a data coordinate together with a finite data/root label.  The
data coordinate is ignored on root regions.  This product representation
retains arbitrary atoms in the original data space and makes all root
regions measurable without selecting points in that space.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.Hypergraphon

open MeasureTheory Palette Function Set
open scoped unitInterval ENNReal BigOperators

universe u
variable {k q : ℕ} {Ω : Type u} [MeasurableSpace Ω]

attribute [local instance] Classical.propDecidable

abbrev JoinLabel (q : ℕ) := Unit ⊕ Fin q
abbrev KernelJoinVertex (q : ℕ) (Ω : Type u) := Ω × JoinLabel q

instance kernelJoinLabel_measurableSingleton : MeasurableSingletonClass (JoinLabel q) where
  measurableSet_singleton _ := measurableSet_sum_iff.mpr
    ⟨MeasurableSet.of_discrete, MeasurableSet.of_discrete⟩

def kernelJoinLabelWeight (q : ℕ) (b w : ℝ) : JoinLabel q → ℝ :=
  Sum.elim (fun _ => b) (fun _ => w)

/-- A finite label law with one data mass and equal root masses. -/
def kernelJoinLabelMeasure (q : ℕ) (b w : ℝ) : Measure (JoinLabel q) :=
  ∑ l, ENNReal.ofReal (kernelJoinLabelWeight q b w l) • Measure.dirac l

instance kernelJoinLabelMeasure_finite (q : ℕ) (b w : ℝ) :
    IsFiniteMeasure (kernelJoinLabelMeasure q b w) := by
  constructor
  simp only [kernelJoinLabelMeasure, Measure.finsetSum_apply, Measure.smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  exact ENNReal.sum_lt_top.mpr (fun _ _ => ENNReal.ofReal_lt_top)

theorem kernelJoinLabelMeasure_singleton (b w : ℝ) (l : JoinLabel q) :
    kernelJoinLabelMeasure q b w {l} = ENNReal.ofReal (kernelJoinLabelWeight q b w l) := by
  rw [kernelJoinLabelMeasure, ← Measure.sum_fintype, Measure.sum_smul_dirac_singleton]

theorem kernelJoinLabelMeasure_probability (b w : ℝ) (hb : 0 ≤ b) (hw : 0 ≤ w)
    (hmass : b + (q : ℝ) * w = 1) : IsProbabilityMeasure (kernelJoinLabelMeasure q b w) := by
  constructor
  unfold kernelJoinLabelMeasure
  simp only [Measure.finsetSum_apply, Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun l _ => by cases l <;> assumption)]
  simp only [kernelJoinLabelWeight, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Finset.sum_const, Finset.card_univ, Fintype.card_unit, Fintype.card_fin, nsmul_eq_mul, Nat.cast_one, one_mul]
  rw [hmass, ENNReal.ofReal_one]

/-- The vertex law of the join: the latent data coordinate and its label are independent. -/
def kernelJoinMeasure (μ : Measure Ω) (q : ℕ) (b w : ℝ) : Measure (KernelJoinVertex q Ω) :=
  μ.prod (kernelJoinLabelMeasure q b w)

instance kernelJoinMeasure_probability (μ : Measure Ω) [IsProbabilityMeasure μ]
    (b w : ℝ) [IsProbabilityMeasure (kernelJoinLabelMeasure q b w)] :
    IsProbabilityMeasure (kernelJoinMeasure μ q b w) := by
  unfold kernelJoinMeasure
  infer_instance

def kernelJoinLabels (x : Coordinates k (Fin k) (KernelJoinVertex q Ω)) : Fin k → JoinLabel q :=
  fun i => (x.1 i).2

def kernelJoinDataCoordinates (x : Coordinates k (Fin k) (KernelJoinVertex q Ω)) :
    Coordinates k (Fin k) Ω := (fun i => (x.1 i).1, x.2)

@[fun_prop] theorem measurable_kernelJoinLabels :
    Measurable (kernelJoinLabels (k := k) (q := q) (Ω := Ω)) := by
  unfold kernelJoinLabels
  fun_prop

@[fun_prop] theorem measurable_kernelJoinDataCoordinates :
    Measurable (kernelJoinDataCoordinates (k := k) (q := q) (Ω := Ω)) := by
  unfold kernelJoinDataCoordinates
  fun_prop

omit [MeasurableSpace Ω] in
theorem hasRoot_comp_perm_iff (t : Fin k → JoinLabel q) (perm : Equiv.Perm (Fin k)) :
    HasRoot (t ∘ perm) ↔ HasRoot t := by
  constructor
  · rintro ⟨i, r, hi⟩
    exact ⟨perm i, r, hi⟩
  · rintro ⟨i, r, hi⟩
    exact ⟨perm.symm i, r, by simpa using hi⟩

omit [MeasurableSpace Ω] in
theorem distinctRoots_comp_perm_iff (t : Fin k → JoinLabel q) (perm : Equiv.Perm (Fin k)) :
    DistinctRoots (t ∘ perm) ↔ DistinctRoots t := by
  constructor
  · intro ht i j r hi hj
    have h := ht (perm.symm i) (perm.symm j) r (by simpa using hi) (by simpa using hj)
    exact perm.symm.injective h
  · intro ht i j r hi hj
    exact perm.injective (ht (perm i) (perm j) r hi hj)

/-- The ordinary join rule on a real kernel: every admissible root-containing tuple has
value one, repeated roots have value zero, and all-data tuples retain the original kernel. -/
def kernelJoin (W : Hypergraphon k Ω) (q : ℕ) : Hypergraphon k (KernelJoinVertex q Ω) where
  value x := if HasRoot (kernelJoinLabels x) then
      if DistinctRoots (kernelJoinLabels x) then 1 else 0
    else W.value (kernelJoinDataCoordinates x)
  measurable_value := by
    have hh : MeasurableSet {x : Coordinates k (Fin k) (KernelJoinVertex q Ω) |
        HasRoot (kernelJoinLabels x)} :=
      measurable_kernelJoinLabels (MeasurableSet.of_discrete (s := {t : Fin k → JoinLabel q | HasRoot t}))
    have hd : MeasurableSet {x : Coordinates k (Fin k) (KernelJoinVertex q Ω) |
        DistinctRoots (kernelJoinLabels x)} :=
      measurable_kernelJoinLabels (MeasurableSet.of_discrete (s := {t : Fin k → JoinLabel q | DistinctRoots t}))
    exact (measurable_const.ite hd measurable_const).ite hh
      (W.measurable_value.comp measurable_kernelJoinDataCoordinates)
  nonneg x := by split_ifs <;> first | positivity | exact W.nonneg _
  le_one x := by split_ifs <;> first | exact le_rfl | exact zero_le_one | exact W.le_one _
  symmetric perm x := by
    have hl : kernelJoinLabels (restrict perm.toEmbedding x) = kernelJoinLabels x ∘ perm := rfl
    have hd : kernelJoinDataCoordinates (restrict perm.toEmbedding x) =
        restrict perm.toEmbedding (kernelJoinDataCoordinates x) := rfl
    simp only [hl, hd, hasRoot_comp_perm_iff, distinctRoots_comp_perm_iff, W.symmetric]

theorem kernelJoin_value_of_mixed (W : Hypergraphon k Ω)
    (x : Coordinates k (Fin k) (KernelJoinVertex q Ω))
    (hh : HasRoot (kernelJoinLabels x)) (hd : DistinctRoots (kernelJoinLabels x)) :
    (W.kernelJoin q).value x = 1 := by simp only [kernelJoin, hh, hd, ite_true]

theorem kernelJoin_value_of_repeated_root (W : Hypergraphon k Ω)
    (x : Coordinates k (Fin k) (KernelJoinVertex q Ω))
    (i j : Fin k) (hij : i ≠ j) (r : Fin q)
    (hi : (x.1 i).2 = Sum.inr r) (hj : (x.1 j).2 = Sum.inr r) :
    (W.kernelJoin q).value x = 0 := by
  have hh : HasRoot (kernelJoinLabels x) := ⟨i, r, hi⟩
  have hd : ¬DistinctRoots (kernelJoinLabels x) := fun h => hij (h i j r hi hj)
  simp only [kernelJoin, hh, hd, ite_true, ite_false]

/-- Within a root class the genuine conditional pair density is zero for every shared coordinate. -/
theorem kernelJoin_conditionalPairDensity_same_root {n : ℕ} (W : Hypergraphon (n+3) Ω)
    (μ : Measure Ω) (b w : ℝ) (x y : KernelJoinVertex q Ω) (r : Fin q)
    (hx : x.2 = Sum.inr r) (hy : y.2 = Sum.inr r) (u : I) :
    (W.kernelJoin q).conditionalPairDensity (kernelJoinMeasure μ q b w) x y u = 0 := by
  unfold conditionalPairDensity
  have hz (z : PairCompletion (n+1) (KernelJoinVertex q Ω)) :
      (W.kernelJoin q).value (pairCoordinates x y (overwritePairCoordinate u z)) = 0 := by
    apply W.kernelJoin_value_of_repeated_root _ 0 1 Fin.zero_ne_one r
    · exact hx
    · exact hy
  simp_rw [hz]
  exact integral_zero _ _

end SingletonTransfer.Structure.Hypergraphon
