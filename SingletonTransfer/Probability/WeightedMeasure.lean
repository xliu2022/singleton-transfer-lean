module

public import SingletonTransfer.Palette.Weight
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Real

/-!
# Finite probability weights as product measures

This bridge identifies the measure-theoretic expectation used by concentration
inequalities with the finite sums used by the palette polynomial.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Probability

open MeasureTheory
open scoped BigOperators ENNReal

universe u v w
variable {C : Type u} [Fintype C] [MeasurableSpace C]

/-- The discrete probability measure associated to a palette weighting. -/
def ofWeight (w : C → ℝ) (hw : Palette.IsProbabilityWeight w) : Measure C :=
  (PMF.ofFintype (fun c => ENNReal.ofReal (w c)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun c _ => hw.1 c), hw.2]
    simp)).toMeasure

instance ofWeight_isProbabilityMeasure (w : C → ℝ) (hw : Palette.IsProbabilityWeight w) :
    IsProbabilityMeasure (ofWeight w hw) := by
  unfold ofWeight
  infer_instance

theorem ofWeight_singleton [MeasurableSingletonClass C]
    (w : C → ℝ) (hw : Palette.IsProbabilityWeight w) (c : C) :
    ofWeight w hw {c} = ENNReal.ofReal (w c) := by
  unfold ofWeight
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton c)]
  rfl

/-- Independent copies of the given colour distribution. -/
def productWeight (I : Type v) [Fintype I] (w : C → ℝ)
    (hw : Palette.IsProbabilityWeight w) : Measure (I → C) :=
  Measure.pi fun _ : I => ofWeight w hw

instance productWeight_isProbabilityMeasure (I : Type v) [Fintype I]
    (w : C → ℝ) (hw : Palette.IsProbabilityWeight w) :
    IsProbabilityMeasure (productWeight I w hw) := by
  unfold productWeight
  infer_instance

/-- Every finite expectation is exactly the corresponding sum of product weights. -/
theorem integral_productWeight [MeasurableSingletonClass C]
    (I : Type v) [Fintype I] [DecidableEq I]
    (w : C → ℝ) (hw : Palette.IsProbabilityWeight w)
    (g : (I → C) → ℝ) :
    (∫ x, g x ∂productWeight I w hw) = ∑ x, g x * ∏ i, w (x i) := by
  classical
  rw [integral_fintype .of_finite]
  apply Finset.sum_congr rfl
  intro x _
  simp only [measureReal_def, productWeight, Measure.pi_singleton,
    ofWeight_singleton, ENNReal.toReal_prod, ENNReal.toReal_ofReal (hw.1 _), smul_eq_mul]
  rw [mul_comm]

/-- The mass of one sample is the product of its coordinate weights. -/
@[simp] theorem productWeight_real_singleton [MeasurableSingletonClass C]
    (I : Type v) [Fintype I] (w : C → ℝ) (hw : Palette.IsProbabilityWeight w)
    (x : I → C) :
    (productWeight I w hw).real {x} = ∏ i, w (x i) := by
  simp only [measureReal_def, productWeight, Measure.pi_singleton,
    ofWeight_singleton, ENNReal.toReal_prod, ENNReal.toReal_ofReal (hw.1 _)]

open Classical in
/-- Every event has exactly its finite sum of product weights. -/
theorem real_productWeight [MeasurableSingletonClass C]
    (I : Type v) [Fintype I] [DecidableEq I]
    (w : C → ℝ) (hw : Palette.IsProbabilityWeight w) (s : Set (I → C)) :
    (productWeight I w hw).real s =
      ∑ x, if x ∈ s then ∏ i, w (x i) else 0 := by
  classical
  have hs : (↑(Finset.univ.filter fun x => x ∈ s) : Set (I → C)) = s := by
    ext x
    simp
  calc
    _ = (productWeight I w hw).real (↑(Finset.univ.filter fun x => x ∈ s)) :=
      congrArg (productWeight I w hw).real hs.symm
    _ = ∑ x ∈ Finset.univ.filter (fun x => x ∈ s),
        (productWeight I w hw).real {x} := (sum_measureReal_singleton _).symm
    _ = _ := by simp only [Finset.sum_filter, productWeight_real_singleton]

end SingletonTransfer.Probability

namespace SingletonTransfer.Probability

open MeasureTheory
open scoped BigOperators

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- A finite union bound produces one sample satisfying every requirement. -/
theorem exists_forall_of_card_mul_tail_lt_one {I : Type v} [Fintype I]
    (bad : I → Set Ω) {p : ℝ} (hbad : ∀ i, μ.real (bad i) ≤ p)
    (hp : (Fintype.card I : ℝ) * p < 1) : ∃ x : Ω, ∀ i, x ∉ bad i := by
  classical
  by_contra h
  push Not at h
  have hcover : (⋃ i, bad i) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact h x
  have hbound := measureReal_iUnion_fintype_le (μ := μ) bad
  rw [hcover, probReal_univ] at hbound
  have hsum : (∑ i, μ.real (bad i)) ≤ (Fintype.card I : ℝ) * p := by
    calc
      _ ≤ ∑ _i : I, p := Finset.sum_le_sum fun i _ => hbad i
      _ = _ := by simp
  exact (not_lt_of_ge (hbound.trans hsum)) hp

end SingletonTransfer.Probability
