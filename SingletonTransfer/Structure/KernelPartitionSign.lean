module

public import Mathlib.MeasureTheory.Measure.MeasuredSets
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Tactic

/-!
# Testing a bounded density on a generating semiring

Finite unions of rectangles suffice to test the sign of a bounded measurable
density. The proof uses approximation in measure, and consequently needs no
countable-generation or atomlessness assumption on the underlying space.
-/

@[expose] public section

namespace SingletonTransfer.Structure.ZeroKernel

open MeasureTheory MeasurableSpace Set Filter
open scoped ENNReal BigOperators symmDiff

universe u

variable {X : Type u} [mX : MeasurableSpace X] {μ : Measure X}

/-- Changing the integration set changes a bounded integral by at most the
bound times the measure of the symmetric difference. -/
theorem norm_setIntegral_sub_le_symmDiff [IsFiniteMeasure μ]
    {f : X → ℝ} (hf : Integrable f μ) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ x, ‖f x‖ ≤ C) {s t : Set X}
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    ‖(∫ x in s, f x ∂μ) - ∫ x in t, f x ∂μ‖ ≤ C * μ.real (s ∆ t) := by
  classical
  let g : X → ℝ := fun x => s.indicator f x - t.indicator f x
  have hg : (s ∆ t).indicator g = g := by
    funext x
    by_cases hxs : x ∈ s <;> by_cases hxt : x ∈ t <;>
      simp [g, Set.mem_symmDiff, hxs, hxt]
  have hgbound : ∀ x, ‖g x‖ ≤ C := by
    intro x
    by_cases hxs : x ∈ s <;> by_cases hxt : x ∈ t <;>
      simp [g, hxs, hxt, hC] <;> simpa only [Real.norm_eq_abs] using hbound x
  calc
    ‖(∫ x in s, f x ∂μ) - ∫ x in t, f x ∂μ‖ =
        ‖∫ x in s ∆ t, g x ∂μ‖ := by
      rw [← integral_indicator (hs.symmDiff ht), hg]
      dsimp [g]
      rw [integral_sub (hf.indicator hs) (hf.indicator ht),
        integral_indicator hs, integral_indicator ht]
    _ ≤ C * μ.real (s ∆ t) :=
      norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) (fun x _ => hgbound x)

/-- Positivity on a generating semiring extends to almost-everywhere positivity.
The semiring is allowed to be uncountable. -/
theorem ae_nonneg_of_setIntegral_nonneg_on_semiring [IsFiniteMeasure μ]
    {𝒞 : Set (Set X)} (h𝒞 : IsSetSemiring 𝒞) (huniv : univ ∈ 𝒞)
    (hgen : mX = generateFrom 𝒞) {f : X → ℝ} (hf : Integrable f μ)
    {C : ℝ} (hC : 0 < C) (hbound : ∀ x, ‖f x‖ ≤ C)
    (hpos : ∀ s ∈ 𝒞, 0 ≤ ∫ x in s, f x ∂μ) :
    ∀ᵐ x ∂μ, 0 ≤ f x := by
  classical
  have hm : ∀ s ∈ 𝒞, MeasurableSet s := by
    intro s hs
    rw [hgen]
    exact measurableSet_generateFrom hs
  have hpos' : ∀ s ∈ supClosure 𝒞, 0 ≤ ∫ x in s, f x ∂μ := by
    intro s hs
    obtain ⟨P, hP⟩ := h𝒞.mem_supClosure_iff.mp hs
    have hU : (⋃ t ∈ P.parts, t) = s := by
      simpa only [Finset.sup_set_eq_biUnion, id_eq] using P.sup_parts
    rw [← hU, integral_biUnion_finset P.parts
      (fun t ht => hm t (hP ht)) P.supIndep.pairwiseDisjoint
      (fun _ _ => hf.integrableOn)]
    exact Finset.sum_nonneg (fun t ht => hpos t (hP ht))
  apply ae_nonneg_of_forall_setIntegral_nonneg hf
  intro s hs _
  by_contra hnegative
  have hnegative' : (∫ x in s, f x ∂μ) < 0 := lt_of_not_ge hnegative
  let ε : ℝ := -(∫ x in s, f x ∂μ) / C
  have hε : 0 < ε := div_pos (neg_pos.mpr hnegative') hC
  obtain ⟨t, ht, hts⟩ :=
    exists_measure_symmDiff_lt_of_generateFrom_isSetSemiring (μ := μ) h𝒞
      ⟨{univ}, Set.countable_singleton _, by simpa using huniv, by simp⟩ hgen hs
      (ENNReal.ofReal_pos.mpr hε)
  have htm : MeasurableSet t := by
    rw [hgen]
    exact measurableSet_generateFrom_of_mem_supClosure ht
  have hts' : μ.real (t ∆ s) < ε := by
    have := (ENNReal.toReal_lt_toReal (measure_ne_top μ (t ∆ s))
      ENNReal.ofReal_ne_top).mpr hts
    simpa only [Measure.real, ENNReal.toReal_ofReal hε.le] using this
  have hn := norm_setIntegral_sub_le_symmDiff hf hC.le hbound htm hs
  have hprod : C * μ.real (t ∆ s) < -(∫ x in s, f x ∂μ) := by
    calc
      C * μ.real (t ∆ s) < C * ε := mul_lt_mul_of_pos_left hts' hC
      _ = -(∫ x in s, f x ∂μ) := by dsimp [ε]; field_simp
  have htpos := hpos' t ht
  rw [Real.norm_eq_abs] at hn
  have := (abs_le.mp hn).2
  linarith

end SingletonTransfer.Structure.ZeroKernel
