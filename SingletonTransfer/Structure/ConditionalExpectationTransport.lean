module

public import SingletonTransfer.Structure.ConditionalExpectationEnergy
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-!
# Measure-preserving transport of conditional-expectation tests

A dense family of `L²` test functions can establish equality of two actual
conditional expectations.  For each test, it is enough to have a genuine
measure-preserving transformation that fixes the observed random variable
almost everywhere and moves the test into the smaller sigma-algebra.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Structure

open MeasureTheory Set
open scoped ENNReal

section Transport

variable {α E 𝕜 : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
  [InnerProductSpace 𝕜 E] [CompleteSpace E]
  {m₁ m₂ m₀ : MeasurableSpace α} {μ : Measure α}

/-- A measure-preserving transformation for each dense test implies
equality of the nested `L²` conditional expectations. -/
theorem condExpL2_eq_of_dense_measurePreserving_tests
    (h12 : m₁ ≤ m₂) (h₂ : m₂ ≤ m₀) (f : Lp E 2 μ)
    (D : Set (Lp E 2 μ))
    (hdense : (lpMeas E 𝕜 m₂ 2 μ : Set (Lp E 2 μ)) ⊆ closure D)
    (htransport : ∀ g ∈ D, ∃ T : α → α, MeasurePreserving T μ μ ∧
      (fun a => f (T a)) =ᵐ[μ] f ∧
      AEStronglyMeasurable[m₁] (fun a => g (T a)) μ) :
    (condExpL2 E 𝕜 h₂ f : Lp E 2 μ) =
      (condExpL2 E 𝕜 (h12.trans h₂) f : Lp E 2 μ) := by
  apply condExpL2_eq_of_dense_transported_tests h12 h₂ f D hdense
  intro g hg
  obtain ⟨T, hT, hfix, hmeas⟩ := htransport g hg
  let U := Lp.compMeasurePreservingₗᵢ (E := E) (p := 2) 𝕜 T hT
  have hUf : U f = f := by
    apply Lp.ext
    exact (Lp.coeFn_compMeasurePreserving f hT).trans hfix
  refine ⟨U g, ?_, U.norm_map g, ?_⟩
  · exact mem_lpMeas_iff_aestronglyMeasurable.mpr
      (hmeas.congr (Lp.coeFn_compMeasurePreserving g hT).symm)
  · simpa only [hUf] using U.inner_map_map f g

end Transport

section AlmostEverywhere

variable {α E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [CompleteSpace E]
  {m₁ m₂ m₀ : MeasurableSpace α} {μ : Measure α} [IsFiniteMeasure μ]

/-- Equality of the actual `L²` projections gives almost-everywhere equality
of mathlib's ordinary conditional expectations of the original function. -/
theorem condExp_ae_eq_of_condExpL2_eq
    (h12 : m₁ ≤ m₂) (h₂ : m₂ ≤ m₀) {f : α → E} (hf : MemLp f 2 μ)
    (heq : (condExpL2 E ℝ h₂ (hf.toLp f) : Lp E 2 μ) =
      (condExpL2 E ℝ (h12.trans h₂) (hf.toLp f) : Lp E 2 μ)) :
    μ[f | m₂] =ᵐ[μ] μ[f | m₁] := by
  have hproj : (condExpL2 E ℝ h₂ (hf.toLp f) : α → E) =ᵐ[μ]
      (condExpL2 E ℝ (h12.trans h₂) (hf.toLp f) : α → E) :=
    Filter.Eventually.of_forall (fun a => congrArg (fun g : Lp E 2 μ => g a) heq)
  exact (hf.condExpL2_ae_eq_condExp (𝕜 := ℝ) h₂).symm.trans
    (hproj.trans (hf.condExpL2_ae_eq_condExp (𝕜 := ℝ) (h12.trans h₂)))

/-- Energy comparison, stated for ordinary conditional expectations. -/
theorem condExp_ae_eq_of_energy_le
    (h12 : m₁ ≤ m₂) (h₂ : m₂ ≤ m₀) {f : α → E} (hf : MemLp f 2 μ)
    (henergy : ‖(condExpL2 E ℝ h₂ (hf.toLp f) : Lp E 2 μ)‖ ^ 2 ≤
      ‖(condExpL2 E ℝ (h12.trans h₂) (hf.toLp f) : Lp E 2 μ)‖ ^ 2) :
    μ[f | m₂] =ᵐ[μ] μ[f | m₁] :=
  condExp_ae_eq_of_condExpL2_eq h12 h₂ hf
    (condExpL2_eq_of_energy_le h12 h₂ (hf.toLp f) henergy)

end AlmostEverywhere

end SingletonTransfer.Structure
