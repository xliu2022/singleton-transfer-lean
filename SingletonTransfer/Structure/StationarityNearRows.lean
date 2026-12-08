module

public import SingletonTransfer.Structure.StationarityNearKernel

/-! # Near-extremal kernels have vanishing actual row variance -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.Hypergraphon

open MeasureTheory Filter
open scoped Topology

universe u v w
variable {n : ℕ} {ι : Type v} {C : ι → Type w} [Countable ι]
  [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]

/-- The row test is chosen from each actual host itself.  Its first
variation is exactly the variance of that host's row density. -/
theorem tendsto_rowDensity_variance_of_near_extremal
    (F : ∀ i, KGraph (n + 2) (C i)) (hFedge : ∀ i, (F i).edges.Nonempty)
    (Ω : ℕ → Type u) [∀ j, MeasurableSpace (Ω j)]
    (W : ∀ j, Hypergraphon (n + 2) (Ω j)) (μ : ∀ j, Measure (Ω j))
    [∀ j, IsProbabilityMeasure (μ j)]
    (hfree : ∀ j i, (W j).homDensity (μ j) (F i) = 0)
    (hnear : Tendsto (fun j => (W j).edgeDensity (μ j)) atTop
      (nhds (OrdinaryDensity.density F))) :
    Tendsto (fun j => ∫ x,
      ((W j).rowDensity (μ j) x - (W j).edgeDensity (μ j)) ^ 2 ∂μ j)
      atTop (nhds 0) := by
  let R j := (W j).rowDensity (μ j)
  let b j := (W j).edgeDensity (μ j)
  let g j := fun x => R j x - b j
  have hRi (j : ℕ) : Integrable (R j) (μ j) := Sampling.integrable_of_range_unit
    ((W j).measurable_rowDensity (μ j)) ((W j).rowDensity_range (μ j))
  have hRmean (j : ℕ) : (∫ x, R j x ∂μ j) = b j := (W j).integral_rowDensity (μ j)
  have hb (j : ℕ) : 0 ≤ b j ∧ b j ≤ 1 := by
    refine ⟨hRmean j ▸ integral_nonneg (fun x => ((W j).rowDensity_range (μ j) x).1), ?_⟩
    have hh := integral_mono (hRi j) (integrable_const (1 : ℝ))
      (fun x => ((W j).rowDensity_range (μ j) x).2)
    simpa only [hRmean, integral_const, probReal_univ, one_smul] using hh
  have hgm (j : ℕ) : Measurable (g j) :=
    ((W j).measurable_rowDensity (μ j)).sub measurable_const
  have hgi (j : ℕ) : Integrable (g j) (μ j) := (hRi j).sub (integrable_const _)
  have hgb (j : ℕ) (x : Ω j) : ‖g j x‖ ≤ 1 := by
    rw [Real.norm_eq_abs]
    have hR : 0 ≤ R j x ∧ R j x ≤ 1 := (W j).rowDensity_range (μ j) x
    change |R j x - b j| ≤ 1
    exact abs_le.mpr ⟨by linarith [(hb j).2], by linarith [(hb j).1]⟩
  have hmean (j : ℕ) : (∫ x, g j x ∂μ j) = 0 := by
    dsimp only [g]
    rw [integral_sub (hRi j) (integrable_const _), hRmean j]
    simp
  have ht := (pairKernel_near_bounded_tests F hFedge Ω W μ hfree hnear g hgm hgb hmean).1
  have hid (j : ℕ) : (∫ x, (g j x)^2 ∂μ j) =
      ∫ p : Ω j × Ω j, (W j).pairKernel (μ j) p.1 p.2 * g j p.1 ∂(μ j).prod (μ j) := by
    have hKt : Integrable (fun p : Ω j × Ω j =>
        (W j).pairKernel (μ j) p.1 p.2 * g j p.1) ((μ j).prod (μ j)) :=
      ((W j).integrable_pairKernel (μ j)).mul_bdd
        ((hgm j).comp measurable_fst).aestronglyMeasurable
        (ae_of_all _ fun p => hgb j p.1)
    rw [integral_prod _ hKt]
    simp only [integral_mul_const]
    change (∫ x, (g j x)^2 ∂μ j) = ∫ x, R j x * g j x ∂μ j
    have hRg : Integrable (fun x => R j x * g j x) (μ j) :=
      (hRi j).mul_bdd (hgm j).aestronglyMeasurable (ae_of_all _ (hgb j))
    have heq : (fun x => (g j x)^2) = (fun x => R j x * g j x - b j * g j x) := by
      funext x
      dsimp only [g]
      ring
    rw [heq, integral_sub hRg ((hgi j).const_mul (b j)), integral_const_mul, hmean j]
    ring
  exact ht.congr (fun j => (hid j).symm)

end SingletonTransfer.Structure.Hypergraphon
