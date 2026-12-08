module

public import SingletonTransfer.Structure.SamplingConvergence
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Choosing actual near-extremal realizations from the sampling theorem

No coupling or variance estimate is needed to select the finite witnesses
used in the zero-class identification argument. The actual first moments,
an almost-sure upper bound, and the ambient implication suffice.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.Sampling

open MeasureTheory Filter
open scoped Topology

universe u

theorem exists_gt_integral_sub_ae {X : Type u} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {f : X → ℝ} (hi : Integrable f μ)
    {P : X → Prop} (hP : ∀ᵐ x ∂μ, P x) {ε : ℝ} (hε : 0 < ε) :
    ∃ x, P x ∧ (∫ y, f y ∂μ) - ε < f x := by
  by_contra h
  push Not at h
  have hle := integral_mono_ae hi (integrable_const ((∫ y, f y ∂μ) - ε))
    (hP.mono (fun x hx => h x hx))
  simp only [integral_const, probReal_univ, one_smul] at hle
  linarith

/-- After discarding finitely many initial orders, one can choose actual
structural samples at every remaining order whose values approach the extremum. -/
theorem exists_near_extremal_realizations
    (X : ℕ → Type u) [∀ n, MeasurableSpace (X n)]
    (μ : ∀ n, Measure (X n)) [∀ n, IsProbabilityMeasure (μ n)]
    (f : ∀ n, X n → ℝ) (hi : ∀ n, Integrable (f n) (μ n))
    {β a : ℝ} (hbound : ∀ n, ∀ᵐ x ∂μ n, f n x ≤ β)
    (hmean : Tendsto (fun n => ∫ x, f n x ∂μ n) atTop (𝓝 β)) (ha : a < β)
    (P Good : ∀ n, X n → Prop) (hP : ∀ n, ∀ᵐ x ∂μ n, P n x)
    (hGood : ∀ n, ∀ᵐ x ∂μ n, a < f n x → Good n x) :
    ∃ N : ℕ, ∃ x : (j : ℕ) → X (j+N),
      (∀ j, P (j+N) (x j) ∧ Good (j+N) (x j)) ∧
      Tendsto (fun j => f (j+N) (x j)) atTop (𝓝 β) := by
  let low (n : ℕ) : ℝ := (∫ x, f n x ∂μ n) - 1 / ((n+1 : ℕ) : ℝ)
  have hε : Tendsto (fun n : ℕ => (1 : ℝ) / ((n+1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat 1).comp (tendsto_add_atTop_nat 1)
  have hlow : Tendsto low atTop (𝓝 β) := by
    simpa only [sub_zero] using hmean.sub hε
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (hlow.eventually (eventually_gt_nhds ha))
  have hex (j : ℕ) : ∃ x : X (j+N),
      (P (j+N) x ∧ f (j+N) x ≤ β ∧ (a < f (j+N) x → Good (j+N) x)) ∧
        low (j+N) < f (j+N) x := by
    exact exists_gt_integral_sub_ae (hi (j+N))
      ((hP (j+N)).and ((hbound (j+N)).and (hGood (j+N))))
      (by positivity : 0 < (1 : ℝ) / (((j+N)+1 : ℕ) : ℝ))
  choose x hx using hex
  refine ⟨N, x, ?_, ?_⟩
  · intro j
    exact ⟨(hx j).1.1, (hx j).1.2.2 ((hN (j+N) (by omega)).trans (hx j).2)⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le
      (hlow.comp (tendsto_add_atTop_nat N)) tendsto_const_nhds
      (fun j => (hx j).2.le) (fun j => (hx j).1.2.1)

end SingletonTransfer.Structure.Sampling
