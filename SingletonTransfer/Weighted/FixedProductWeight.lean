module

public import SingletonTransfer.Weighted.FixedSampling
public import SingletonTransfer.Weighted.Sections

/-! # A prescribed coordinate as one deterministic product factor -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.WeightedKernel

open scoped BigOperators

universe u v

attribute [local instance] Classical.propDecidable

variable {I : Type u} {X : Type v} [Fintype I] [DecidableEq I]
  [Fintype X] [DecidableEq X]

def pointWeight (a : X) (x : X) : ℝ := if x = a then 1 else 0

theorem isProbabilityWeight_pointWeight (a : X) : Palette.IsProbabilityWeight (pointWeight a) := by
  constructor
  · intro x; unfold pointWeight; split_ifs <;> norm_num
  · simp [pointWeight]

theorem mean_pointWeight (a : X) (f : X → ℝ) : mean (pointWeight a) f = f a := by
  simp [mean, pointWeight]

def fixedFactors (μ : X → ℝ) (i : I) (a : X) (j : I) : X → ℝ :=
  if j = i then pointWeight a else μ

omit [Fintype X] in
theorem fixedWeight_eq_piWeight (μ : X → ℝ) (i : I) (a : X) :
    fixedWeight μ i a = piWeight (fixedFactors μ i a) := by
  funext t
  rw [piWeight, Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ i)]
  have hrest : (∏ j ∈ Finset.univ \ {i}, fixedFactors μ i a j (t j)) =
      ∏ j ∈ Finset.univ.erase i, μ (t j) := by
    apply Finset.prod_congr
    · ext j; simp
    · intro j hj
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      simp only [fixedFactors, hji, ite_false]
  rw [hrest]
  simp only [fixedFactors, ite_true, pointWeight, fixedWeight, ite_mul, one_mul, zero_mul]
  split_ifs
  · apply Finset.prod_congr
    · ext j; simp
    · intro j _; rfl
  · rfl

theorem mean_fixedFactors {μ : X → ℝ} (hμ : Palette.IsProbabilityWeight μ)
    (i : I) (a : X) (f : (I → X) → ℝ) :
    mean (piWeight (fixedFactors μ i a)) f = coordinateMean (fun _ : I => μ) f i a := by
  rw [← fixedWeight_eq_piWeight]
  exact sum_fixedWeight_mul_update hμ i a f

end SingletonTransfer.WeightedKernel
