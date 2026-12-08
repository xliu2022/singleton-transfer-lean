module

public import SingletonTransfer.Structure.SamplingSaturation

/-!
# The measurable extremal classification on the original probability space

Every conclusion is obtained from the original singleton forbidden density
and extremal edge density. The partition is the proved zero-class partition;
the data kernel is the genuine normalized residual restriction.
-/

@[expose] public section

noncomputable section
set_option maxHeartbeats 1600000
namespace SingletonTransfer.Structure.Hypergraphon

open MeasureTheory ProbabilityTheory Sampling Set Palette
open scoped unitInterval

universe u v w
variable {n : ℕ} {Ω : Type u} [MeasurableSpace Ω]
variable {ι : Type v} {C : ι → Type w}
  [Fintype ι] [Nonempty ι] [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]

attribute [local instance] Classical.propDecidable

/-- The forward measurable classification in Theorem 3.1: exactly `q`
equal positive root regions, an extremal genuinely `F`-free residual kernel,
and the actual join rule almost everywhere on the original coordinates. -/
theorem measurable_extremal_classification
    (F : ∀ i, KGraph (n+3) (C i)) (hF : ∀ i, (F i).edges.Nonempty)
    (q : ℕ) (hq : forbiddenThreshold (n+3) C ≤ q)
    (W : Hypergraphon (n+3) Ω) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hH : W.homDensity μ (forbiddenGraph F hF (by omega) q hq) = 0)
    (hext : W.edgeDensity μ =
      OrdinaryDensity.density (fun _ : Unit => forbiddenGraph F hF (by omega) q hq)) :
    ∃ center : ℝ, ∃ A : Fin q → Set Ω,
      center ∈ Ioo (0 : ℝ) 1 ∧
      phiObjectiveSlope q (n+3) (OrdinaryDensity.density F) center = 0 ∧
      (∀ i, MeasurableSet (A i) ∧ 0 < μ (A i) ∧ μ.real (A i) = center / q) ∧
      Pairwise (fun i j => Disjoint (A i) (A j)) ∧
      (∀ᵐ x ∂μ, ∀ᵐ y ∂μ, W.pairKernel μ x y = 0 ↔ ∃ i, x ∈ A i ∧ y ∈ A i) ∧
      μ.real (zeroClassResidual A) = 1-center ∧
      (∀ i, W.homDensity μ[|zeroClassResidual A] (F i) = 0) ∧
      W.edgeDensity μ[|zeroClassResidual A] = OrdinaryDensity.density F ∧
      (∀ᵐ x : Coordinates (n+3) (Fin (n+3)) Ω ∂coordinateMeasure μ,
        W.value x = if HasZeroClass A x.1 then
          (if DistinctZeroClasses A x.1 then 1 else 0) else W.value x) ∧
      (∀ᵐ p : (Ω × Ω) × I ∂(μ.prod μ).prod (volume : Measure I),
        W.conditionalPairDensity μ p.1.1 p.1.2 p.2 = W.pairKernel μ p.1.1 p.1.2) := by
  obtain ⟨center, A, hc, hslope, hA, hdisj, hzero, _, hstation⟩ :=
    exists_finite_zeroClasses_of_extremal F hF q hq W μ hH hext
  have hnum := proposition_2_3.{v, w, 0} F hF (by omega) q hq
  have hqpos : 0 < q := by have := hnum.1; omega
  have hthreshold : (n+1)*(n+2) < q := by
    simpa only [show n+3-1 = n+2 by omega, show n+3-2 = n+1 by omega, Nat.mul_comm]
      using hnum.2.1
  have hmeas := fun i => (hA i).1
  have hpos := fun i => (hA i).2.1
  have hmasses := fun i => (hA i).2.2
  have hRmass := zeroClassResidual_mass hqpos μ A hmeas hdisj hmasses
  have hR : μ (zeroClassResidual A) ≠ 0 := by
    intro hh
    have hz : μ.real (zeroClassResidual A) = 0 := by simp [measureReal_def, hh]
    rw [hRmass] at hz
    linarith only [hc.2, hz]
  let : IsProbabilityMeasure μ[|zeroClassResidual A] := cond_isProbabilityMeasure hR
  let : ∀ l, IsProbabilityMeasure (zeroClassConditionalLaw μ A l) :=
    zeroClassConditionalLaw_probability μ A hpos hR
  have hdatafree : ∀ i, W.homDensity μ[|zeroClassResidual A] (F i) = 0 :=
    residual_homDensity_zero F hF q hq W μ hH hext A hmeas hpos hdisj hzero hstation hc hslope hmasses
  have hdatabound := W.edgeDensity_le_ordinaryDensity_general F hF μ[|zeroClassResidual A] hdatafree
  have hopt := phi_eq_at_stationarity q (n+1) hnum.1 hthreshold
    (OrdinaryDensity.density_le_one hF) ⟨hc.1.le, hc.2.le⟩ hslope
  have hmeans := W.conditionalCell_means_eq_labelRule μ A hmeas hpos hdisj hzero hqpos hc hmasses
    hdatabound ((hext.trans hnum.2.2.2.2.2.1).trans hopt)
  have hn : ¬HasRoot (fun _ : Fin (n+3) => (Sum.inl () : JoinLabel q)) := by
    rintro ⟨a, r, h⟩
    cases h
  have hdataeq := hmeans (fun _ => Sum.inl ())
  rw [ite_eq_right hn, W.averagedEdgeValue_allData μ A _ hn] at hdataeq
  have hsat := W.ae_value_eq_one_on_mixed_zeroClasses μ A hmeas hdisj
    (fun f hr hd => by rw [hmeans f, ite_eq_left hr, ite_eq_left hd])
  have hrep := W.ae_value_eq_zero_of_repeated_zeroClass μ A hmeas hzero
  refine ⟨center, A, hc, hslope, hA, hdisj, hzero, hRmass, hdatafree, hdataeq, ?_, hstation⟩
  filter_upwards [hsat, hrep] with x hx hr
  by_cases hh : HasZeroClass A x.1
  · rw [ite_eq_left hh]
    by_cases hd : DistinctZeroClasses A x.1
    · rw [ite_eq_left hd]
      exact hx hh hd
    · rw [ite_eq_right hd]
      exact hr hd
  · rw [ite_eq_right hh]

end SingletonTransfer.Structure.Hypergraphon
