module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# Finite information is dense in the generated L² space

For a directed family of sub-sigma-algebras, the closed linear span of their
actual measurable L² subspaces is the subspace for their supremum.  This is
proved by a pi-lambda argument on set integrals, not assumed as an array
representation principle.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure

open MeasureTheory
open scoped ENNReal

variable {Ω ι : Type*} [m₀ : MeasurableSpace Ω] {μ : Measure Ω}

/-- Vanishing on the sets of a directed family extends to its generated
sigma-algebra. -/
theorem setIntegral_zero_iSup_of_directed [Nonempty ι]
    (m : ι → MeasurableSpace Ω) (hm : ∀ i, m i ≤ m₀)
    (hd : Directed (· ≤ ·) m) {f : Ω → ℝ} (hf : Integrable f μ)
    (hz : ∀ i s, MeasurableSet[m i] s → ∫ x in s, f x ∂μ = 0)
    {s : Set Ω} (hs : MeasurableSet[⨆ i, m i] s) :
    ∫ x in s, f x ∂μ = 0 := by
  have hle : (⨆ i, m i) ≤ m₀ := iSup_le hm
  have hpi : IsPiSystem {s : Set Ω | ∃ i, MeasurableSet[m i] s} := by
    intro s hs t ht _
    obtain ⟨i, hi⟩ := hs
    obtain ⟨j, hj⟩ := ht
    obtain ⟨l, hil, hjl⟩ := hd i j
    exact ⟨l, (hil _ hi).inter (hjl _ hj)⟩
  have hu : ∫ x, f x ∂μ = 0 := by
    simpa only [Measure.restrict_univ] using hz (Classical.arbitrary ι) Set.univ
      MeasurableSet.univ
  induction s, hs using
      MeasurableSpace.induction_on_inter (MeasurableSpace.measurableSpace_iSup_eq m) hpi with
  | empty => simp only [Measure.restrict_empty, integral_zero_measure]
  | basic s hs =>
      obtain ⟨i, hi⟩ := hs
      exact hz i s hi
  | compl s hs ih =>
      rw [setIntegral_compl (hle _ hs) hf, hu, ih, sub_self]
  | iUnion s hdisj hmeas ih =>
      rw [integral_iUnion (fun n => hle _ (hmeas n)) hdisj hf.integrableOn]
      simp only [ih, tsum_zero]

/-- The directed finite-information subspaces are dense in the actual
measurable subspace for their supremum. -/
theorem lpMeas_iSup_eq_closure [IsFiniteMeasure μ] [Nonempty ι]
    (m : ι → MeasurableSpace Ω) (hm : ∀ i, m i ≤ m₀)
    (hd : Directed (· ≤ ·) m) :
    lpMeas ℝ ℝ (⨆ i, m i) 2 μ =
      (⨆ i, lpMeas ℝ ℝ (m i) 2 μ).topologicalClosure := by
  let hle : (⨆ i, m i) ≤ m₀ := iSup_le hm
  let T : Submodule ℝ (Lp ℝ 2 μ) := ⨆ i, lpMeas ℝ ℝ (m i) 2 μ
  apply le_antisymm
  · rw [← Submodule.orthogonal_orthogonal_eq_closure]
    intro x hx
    apply (Tᗮ).mem_orthogonal x |>.2
    intro y hy
    have hyi (i : ι) {s : Set Ω} (hs : MeasurableSet[m i] s) :
        ∫ ω in s, y ω ∂μ = 0 := by
      rw [← L2.inner_indicatorConstLp_one (𝕜 := ℝ) (hm i _ hs) (measure_ne_top μ s) y]
      exact hy _ ((le_iSup (fun i => lpMeas ℝ ℝ (m i) 2 μ) i)
        (mem_lpMeas_indicatorConstLp (hm i) hs (measure_ne_top μ s)))
    have hyInt : Integrable y μ := (Lp.memLp y).integrable (by norm_num)
    have hz : (condExpL2 ℝ ℝ hle y : Lp ℝ 2 μ) = 0 := by
      rw [Lp.eq_zero_iff_ae_eq_zero]
      apply Lp.ae_eq_zero_of_forall_setIntegral_eq_zero' ℝ hle
        (condExpL2 ℝ ℝ hle y : Lp ℝ 2 μ) (by norm_num) (by simp)
      · intro s _ hμs
        exact integrableOn_condExpL2_of_measure_ne_top hle hμs.ne y
      · intro s hs _
        rw [integral_condExpL2_eq_of_fin_meas_real (hm := hle) y hs (measure_ne_top μ s)]
        exact setIntegral_zero_iSup_of_directed m hm hd hyInt (fun i s hs => hyi i hs) hs
      · exact aestronglyMeasurable_condExpL2 hle y
    calc
      inner ℝ y x = inner ℝ (condExpL2 ℝ ℝ hle y : Lp ℝ 2 μ) x :=
        (inner_condExpL2_eq_inner_fun hle y x hx).symm
      _ = 0 := by rw [hz, inner_zero_left]
  · apply Submodule.topologicalClosure_minimal
    · apply iSup_le
      intro i x hx
      exact hx.mono (le_iSup m i)
    · exact isClosed_aestronglyMeasurable hle

end SingletonTransfer.Structure
