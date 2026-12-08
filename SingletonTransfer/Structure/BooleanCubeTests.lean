module

public import SingletonTransfer.Structure.CompactMoments

/-!
# Arbitrary finite Boolean tests as continuous cube tests

A finite truth table has an explicit multilinear extension to the compact
unit cube.  Thus every predicate of thresholded pairs and sampled edges is
a legitimate continuous test of their actual joint law.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.CompactMoments

open MeasureTheory Filter
open scoped BigOperators Topology unitInterval

universe u
variable {ι : Type u} [Fintype ι]
attribute [local instance] Classical.propDecidable

def booleanPoint (b : ι → Bool) : Cube ι := fun i => if b i then 1 else 0

def booleanWeight (b : ι → Bool) (x : Cube ι) : ℝ :=
  ∏ i, if b i then (x i : ℝ) else 1 - (x i : ℝ)

def booleanExtension (f : (ι → Bool) → ℝ) : C(Cube ι, ℝ) where
  toFun x := ∑ b : ι → Bool, f b * booleanWeight b x
  continuous_toFun := by
    unfold booleanWeight
    apply continuous_finsetSum
    intro b _
    apply continuous_const.mul
    apply continuous_finsetProd
    intro i _
    cases b i <;> simp only [Bool.false_eq_true, ite_false, ite_true]
    · exact continuous_const.sub (continuous_subtype_val.comp (continuous_apply i))
    · exact continuous_subtype_val.comp (continuous_apply i)

theorem booleanWeight_booleanPoint (b c : ι → Bool) :
    booleanWeight b (booleanPoint c) = if b = c then 1 else 0 := by
  classical
  by_cases hbc : b = c
  · subst c
    rw [ite_eq_left rfl]
    apply Finset.prod_eq_one
    intro i _
    cases hbi : b i <;> simp [booleanPoint, hbi]
  · rw [ite_eq_right hbc]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hbc
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    cases hbi : b i <;> cases hci : c i <;> simp_all [booleanPoint]

@[simp] theorem booleanExtension_booleanPoint (f : (ι → Bool) → ℝ) (b : ι → Bool) :
    booleanExtension f (booleanPoint b) = f b := by
  simp only [booleanExtension, ContinuousMap.coe_mk, booleanWeight_booleanPoint]
  simp

/-- Weak convergence of the actual cube laws controls every finite truth table. -/
theorem tendsto_integral_booleanExtension
    {μn : ℕ → ProbabilityMeasure (Cube ι)} {μ : ProbabilityMeasure (Cube ι)}
    (hμ : Tendsto μn atTop (nhds μ)) (f : (ι → Bool) → ℝ) :
    Tendsto (fun j => ∫ x, booleanExtension f x ∂(μn j : Measure (Cube ι))) atTop
      (nhds (∫ x, booleanExtension f x ∂(μ : Measure (Cube ι)))) := by
  exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ)
    (BoundedContinuousFunction.mkOfCompact (booleanExtension f))

end SingletonTransfer.Structure.CompactMoments
