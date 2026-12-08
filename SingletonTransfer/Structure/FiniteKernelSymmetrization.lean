module

public import SingletonTransfer.Structure.UniversalKernelSampler
public import Mathlib.Probability.Kernel.Composition.MapComap
public import Mathlib.Algebra.Group.Action.Basic

/-!
# Actual finite-group averaging of probability kernels

The symmetrized kernel is the normalized finite sum of the original kernel
along its input orbit. It is everywhere invariant. If the original kernel is
invariant almost everywhere for each group element, the normalized sum agrees
with it almost everywhere. The universal measure-determined sampler then
provides an everywhere invariant sampling function with the original laws
almost everywhere.

No standard-Borel assumption on the input space is needed. Standard Borel and
nonempty assumptions on the output appear only when a sampler is constructed.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.FiniteKernelSymmetrization

open MeasureTheory ProbabilityTheory Function
open scoped BigOperators ENNReal unitInterval

variable (G : Type*) [Group G] [Fintype G]
variable {X C : Type*} [MeasurableSpace X] [MeasurableSpace C] [MulAction G X]

/-- The genuine finite orbit average, using pullbacks and finite sums of kernels. -/
def symmetrize (κ : Kernel X C) (hact : ∀ g : G, Measurable (fun x : X => g • x)) :
    Kernel X C where
  toFun x := (Fintype.card G : ℝ≥0∞)⁻¹ •
    (∑ g : G, κ.comap (fun x => g • x) (hact g)) x
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    simp only [Measure.smul_apply, smul_eq_mul]
    exact measurable_const.mul ((Measure.measurable_coe hs).comp
      (∑ g : G, κ.comap (fun x => g • x) (hact g)).measurable)

theorem symmetrize_apply (κ : Kernel X C)
    (hact : ∀ g : G, Measurable (fun x : X => g • x)) (x : X) :
    symmetrize G κ hact x = (Fintype.card G : ℝ≥0∞)⁻¹ • ∑ g : G, κ (g • x) := by
  change (Fintype.card G : ℝ≥0∞)⁻¹ •
      (∑ g : G, κ.comap (fun x => g • x) (hact g)) x = _
  simp only [sum_apply, Kernel.comap_apply]

theorem measurable_symmetrize (κ : Kernel X C)
    (hact : ∀ g : G, Measurable (fun x : X => g • x)) :
    Measurable (symmetrize G κ hact) := (symmetrize G κ hact).measurable

private theorem inv_card_mul_card :
    (Fintype.card G : ℝ≥0∞)⁻¹ * (Fintype.card G : ℝ≥0∞) = 1 :=
  ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_ne_zero)
    (ENNReal.natCast_ne_top _)

instance symmetrize_markov (κ : Kernel X C) [IsMarkovKernel κ]
    (hact : ∀ g : G, Measurable (fun x : X => g • x)) :
    IsMarkovKernel (symmetrize G κ hact) where
  isProbabilityMeasure x := ⟨by
    rw [symmetrize_apply, Measure.smul_apply, Measure.finsetSum_apply]
    simp only [measure_univ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one, smul_eq_mul]
    exact inv_card_mul_card G⟩

/-- Right multiplication permutes the finite orbit sum, giving exact invariance. -/
theorem symmetrize_invariant (κ : Kernel X C)
    (hact : ∀ g : G, Measurable (fun x : X => g • x)) (g : G) (x : X) :
    symmetrize G κ hact (g • x) = symmetrize G κ hact x := by
  rw [symmetrize_apply, symmetrize_apply]
  congr 1
  apply Fintype.sum_equiv (Equiv.mulRight g)
  intro h
  change κ (h • (g • x)) = κ ((h * g) • x)
  rw [mul_smul]

/-- At any point where all orbit values coincide, averaging changes nothing. -/
theorem symmetrize_eq_of_invariant_at (κ : Kernel X C)
    (hact : ∀ g : G, Measurable (fun x : X => g • x)) (x : X)
    (hx : ∀ g : G, κ (g • x) = κ x) : symmetrize G κ hact x = κ x := by
  apply Measure.ext
  intro s hs
  rw [symmetrize_apply, Measure.smul_apply, Measure.finsetSum_apply]
  simp only [hx, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, smul_eq_mul]
  rw [← mul_assoc, inv_card_mul_card, one_mul]

/-- Only finitely many null sets are joined; no invariance assumption on ν is needed. -/
theorem symmetrize_ae_eq (κ : Kernel X C)
    (hact : ∀ g : G, Measurable (fun x : X => g • x)) (ν : Measure X)
    (hinv : ∀ g : G, ∀ᵐ x ∂ν, κ (g • x) = κ x) :
    symmetrize G κ hact =ᵐ[ν] κ := by
  filter_upwards [ae_all_iff.mpr hinv] with x hx
  exact symmetrize_eq_of_invariant_at G κ hact x hx

theorem symmetrize_eq_self (κ : Kernel X C)
    (hact : ∀ g : G, Measurable (fun x : X => g • x))
    (hinv : ∀ (g : G) (x : X), κ (g • x) = κ x) : symmetrize G κ hact = κ := by
  apply DFunLike.ext
  intro x
  exact symmetrize_eq_of_invariant_at G κ hact x (fun g => hinv g x)

theorem symmetrize_idempotent (κ : Kernel X C)
    (hact : ∀ g : G, Measurable (fun x : X => g • x)) :
    symmetrize G (symmetrize G κ hact) hact = symmetrize G κ hact :=
  symmetrize_eq_self G _ hact (symmetrize_invariant G κ hact)

section Sampling

variable [StandardBorelSpace C] [Nonempty C]

/-- The actual universal sampler of the averaged probability kernel. -/
def symmetricSampler (κ : Kernel X C) [IsMarkovKernel κ]
    (hact : ∀ g : G, Measurable (fun x : X => g • x)) : X → I → C :=
  UniversalKernelSampler.sampleKernel (symmetrize G κ hact)

theorem measurable_symmetricSampler (κ : Kernel X C) [IsMarkovKernel κ]
    (hact : ∀ g : G, Measurable (fun x : X => g • x)) :
    Measurable (uncurry (symmetricSampler G κ hact)) :=
  UniversalKernelSampler.measurable_sampleKernel _

/-- Exact pointwise symmetry holds for every parameter and every uniform input. -/
theorem symmetricSampler_invariant (κ : Kernel X C) [IsMarkovKernel κ]
    (hact : ∀ g : G, Measurable (fun x : X => g • x)) (g : G) (x : X) (u : I) :
    symmetricSampler G κ hact (g • x) u = symmetricSampler G κ hact x u :=
  UniversalKernelSampler.sampleKernel_invariant (symmetrize G κ hact)
    (fun x => g • x) (symmetrize_invariant G κ hact g) x u

theorem symmetricSampler_map (κ : Kernel X C) [IsMarkovKernel κ]
    (hact : ∀ g : G, Measurable (fun x : X => g • x)) (x : X) :
    (volume : Measure I).map (symmetricSampler G κ hact x) = symmetrize G κ hact x :=
  UniversalKernelSampler.sampleKernel_map _ x

/-- The invariant sampler retains the original conditional laws almost everywhere. -/
theorem symmetricSampler_map_ae (κ : Kernel X C) [IsMarkovKernel κ]
    (hact : ∀ g : G, Measurable (fun x : X => g • x)) (ν : Measure X)
    (hinv : ∀ g : G, ∀ᵐ x ∂ν, κ (g • x) = κ x) :
    ∀ᵐ x ∂ν, (volume : Measure I).map (symmetricSampler G κ hact x) = κ x := by
  filter_upwards [symmetrize_ae_eq G κ hact ν hinv] with x hx
  exact (symmetricSampler_map G κ hact x).trans hx

/-- A jointly measurable, everywhere invariant realization with the original
kernel laws almost everywhere, obtained from the actual finite average. -/
theorem exists_symmetric_realization_ae (κ : Kernel X C) [IsMarkovKernel κ]
    (hact : ∀ g : G, Measurable (fun x : X => g • x)) (ν : Measure X)
    (hinv : ∀ g : G, ∀ᵐ x ∂ν, κ (g • x) = κ x) :
    ∃ T : X → I → C,
      Measurable (uncurry T) ∧
      (∀ (g : G) (x : X) (u : I), T (g • x) u = T x u) ∧
      (∀ᵐ x ∂ν, (volume : Measure I).map (T x) = κ x) :=
  ⟨symmetricSampler G κ hact, measurable_symmetricSampler G κ hact,
    symmetricSampler_invariant G κ hact, symmetricSampler_map_ae G κ hact ν hinv⟩

end Sampling

end SingletonTransfer.Structure.FiniteKernelSymmetrization
