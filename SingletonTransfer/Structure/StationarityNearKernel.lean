module

public import SingletonTransfer.Structure.StationarityNearMax
public import SingletonTransfer.Structure.StationarityKernel
public import SingletonTransfer.Structure.SamplingGeneralBound

/-!
# Actual near-extremal kernels are uniformly near-stationary

The vertex laws and bounded tests may vary at every order.  Freeness is
preserved by the actual linear tilts, and their densities obey the proved
ordinary Turán bound.  Thus no local maximality or approximate negativity
is supplied as a premise.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.Hypergraphon

open MeasureTheory Stationarity Filter
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

universe u v w
variable {k : ℕ} {ι : Type v} {C : ι → Type w} [Countable ι]
  [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]

/-- Near-extremality supplies the first and second variation tests for
every sequence of bounded mean-zero perturbations on the original spaces. -/
theorem vertexTilt_near_stationarity
    (F : ∀ i, KGraph k (C i)) (hFedge : ∀ i, (F i).edges.Nonempty)
    (Ω : ℕ → Type u) [∀ j, MeasurableSpace (Ω j)]
    (W : ∀ j, Hypergraphon k (Ω j)) (μ : ∀ j, Measure (Ω j))
    [∀ j, IsProbabilityMeasure (μ j)]
    (hfree : ∀ j i, (W j).homDensity (μ j) (F i) = 0)
    (hnear : Tendsto (fun j => (W j).edgeDensity (μ j)) atTop
      (nhds (OrdinaryDensity.density F)))
    (g : ∀ j, Ω j → ℝ) (hgm : ∀ j, Measurable (g j))
    (hgb : ∀ j x, ‖g j x‖ ≤ 1) (hmean : ∀ j, (∫ x, g j x ∂μ j) = 0) :
    Tendsto (fun j =>
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun S => S.card = 1),
        (W j).vertexMoment (μ j) (g j) S) atTop (nhds 0) ∧
    Tendsto (fun j => max
      (∑ S ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun S => S.card = 2),
        (W j).vertexMoment (μ j) (g j) S) 0) atTop (nhds 0) := by
  apply bounded_tiltedExpectation_near_stationarity
    (fun j => Coordinates k (Fin k) (Ω j)) (fun j => coordinateMeasure (μ j))
    (fun j => (W j).value) (fun j i x => g j (x.1 i))
    (fun j => (W j).measurable_value)
    (fun j i => (hgm j).comp ((measurable_pi_apply i).comp measurable_fst))
    (fun j x => by simpa only [Real.norm_eq_abs, abs_of_nonneg ((W j).nonneg x)]
      using (W j).le_one x) (fun j _ x => hgb j _) (OrdinaryDensity.density F)
  · intro j t ht
    have hgi : Integrable (g j) (μ j) := (integrable_const (1 : ℝ)).mono'
      (hgm j).aestronglyMeasurable (ae_of_all _ (hgb j))
    have hn : ∀ x, 0 ≤ 1 + t * g j x := linearTilt_nonneg_of_abs_le
      (by norm_num : (0 : ℝ) < 1) (hgb j) (by simpa only [div_one] using ht)
    let : IsProbabilityMeasure (linearTilt (μ j) (g j) t) :=
      linearTilt_probability (μ j) (g j) hgi (hmean j) t hn
    have hac := linearTilt_absolutelyContinuous (μ j) (g j) t
    have hf i := (W j).homDensity_zero_of_absolutelyContinuous (μ j)
      (linearTilt (μ j) (g j) t) hac (F i) (hfree j i)
    have h := (W j).edgeDensity_le_ordinaryDensity_general F hFedge
      (linearTilt (μ j) (g j) t) hf
    rwa [(W j).edgeDensity_linearTilt (μ j) (g j) (hgm j) t hn] at h
  · exact hnear

/-- The actual pair-kernel tests have vanishing linear moment and
asymptotically nonpositive quadratic moment.  This holds uniformly in
any selected bounded tests, including tests depending on each host. -/
theorem pairKernel_near_bounded_tests {n : ℕ}
    (F : ∀ i, KGraph (n + 2) (C i)) (hFedge : ∀ i, (F i).edges.Nonempty)
    (Ω : ℕ → Type u) [∀ j, MeasurableSpace (Ω j)]
    (W : ∀ j, Hypergraphon (n + 2) (Ω j)) (μ : ∀ j, Measure (Ω j))
    [∀ j, IsProbabilityMeasure (μ j)]
    (hfree : ∀ j i, (W j).homDensity (μ j) (F i) = 0)
    (hnear : Tendsto (fun j => (W j).edgeDensity (μ j)) atTop
      (nhds (OrdinaryDensity.density F)))
    (g : ∀ j, Ω j → ℝ) (hgm : ∀ j, Measurable (g j))
    (hgb : ∀ j x, ‖g j x‖ ≤ 1) (hmean : ∀ j, (∫ x, g j x ∂μ j) = 0) :
    Tendsto (fun j => ∫ p : Ω j × Ω j,
      (W j).pairKernel (μ j) p.1 p.2 * g j p.1 ∂(μ j).prod (μ j)) atTop (nhds 0) ∧
    Tendsto (fun j => max (∫ p : Ω j × Ω j,
      (W j).pairKernel (μ j) p.1 p.2 * g j p.1 * g j p.2 ∂(μ j).prod (μ j)) 0)
      atTop (nhds 0) := by
  obtain ⟨hfirst, hsecond⟩ := vertexTilt_near_stationarity F hFedge Ω W μ hfree hnear g hgm hgb hmean
  have h01 : (0 : Fin (n+2)) ≠ 1 := Fin.zero_ne_one
  have hi (j : ℕ) (S : Finset (Fin (n+2))) :
      Integrable (fun x : Coordinates (n+2) (Fin (n+2)) (Ω j) =>
        (W j).value x * ∏ i ∈ S, g j (x.1 i)) (coordinateMeasure (μ j)) :=
    integrable_mixedMoment_of_bounded (coordinateMeasure (μ j)) (W j).value
      (fun i x => g j (x.1 i)) (W j).measurable_value
      (fun i => (hgm j).comp ((measurable_pi_apply i).comp measurable_fst))
      (C := 1) (M := 1) (by norm_num)
      (fun x => by simpa only [Real.norm_eq_abs, abs_of_nonneg ((W j).nonneg x)]
        using (W j).le_one x) (fun _ x => hgb j _) S
  have hfirstEq j :
      (∑ S ∈ (Finset.univ : Finset (Finset (Fin (n+2)))).filter (fun S => S.card = 1),
        (W j).vertexMoment (μ j) (g j) S) = (n+2 : ℝ) *
        (∫ p : Ω j × Ω j, (W j).pairKernel (μ j) p.1 p.2 * g j p.1 ∂(μ j).prod (μ j)) := by
    rw [(W j).sum_vertexMoment_card (μ j) (g j) {0} 1 (by simp), Nat.choose_one_right]
    have h := (W j).integral_value_mul_pairTest (μ j) (fun p => g j p.1)
      (by simpa only [Finset.prod_singleton] using hi j {0})
    simpa only [vertexMoment, Finset.prod_singleton, Nat.cast_add, Nat.cast_ofNat] using
      congrArg (fun x : ℝ => (n+2 : ℝ) * x) h
  have hsecondEq j :
      (∑ S ∈ (Finset.univ : Finset (Finset (Fin (n+2)))).filter (fun S => S.card = 2),
        (W j).vertexMoment (μ j) (g j) S) = ((n+2).choose 2 : ℝ) *
        (∫ p : Ω j × Ω j, (W j).pairKernel (μ j) p.1 p.2 * g j p.1 * g j p.2
          ∂(μ j).prod (μ j)) := by
    rw [(W j).sum_vertexMoment_card (μ j) (g j) {0,1} 2 (by simp [h01])]
    have h := (W j).integral_value_mul_pairTest (μ j) (fun p => g j p.1 * g j p.2)
      (by simpa [h01] using hi j {0,1})
    simpa only [vertexMoment, Finset.prod_pair h01, mul_assoc] using
      congrArg (fun x : ℝ => ((n+2).choose 2 : ℝ) * x) h
  have hk : (n+2 : ℝ) ≠ 0 := by positivity
  have hc : (0 : ℝ) < (n+2).choose 2 := by
    exact_mod_cast Nat.choose_pos (by omega : 2 ≤ n+2)
  constructor
  · have h := hfirst.div_const (n+2 : ℝ)
    rw [zero_div] at h
    apply h.congr'
    exact Eventually.of_forall fun j => by
      dsimp only
      rw [hfirstEq, mul_div_cancel_left₀ _ hk]
  · have h := hsecond.div_const ((n+2).choose 2 : ℝ)
    rw [zero_div] at h
    apply h.congr'
    exact Eventually.of_forall fun j => by
      dsimp only
      rw [hsecondEq, ← max_div_div_right hc.le, zero_div, mul_div_cancel_left₀ _ hc.ne']

end SingletonTransfer.Structure.Hypergraphon
