module

public import SingletonTransfer.Structure.SamplingRootForcing
public import SingletonTransfer.Structure.SamplingFullClasses
public import Mathlib.Data.Fin.Embedding

/-!
# The genuine residual restriction is forbidden-family free

One fixed block suffices. Its prescribed-copy probability is exactly the
conditional kernel hom density. High-density transversal samples exclude
that copy, while the probability of the low-density event tends to zero.
This avoids any coupling of different sample orders.
-/

@[expose] public section

noncomputable section
set_option maxHeartbeats 1500000
namespace SingletonTransfer.Structure.Hypergraphon

open MeasureTheory ProbabilityTheory Sampling Filter Set Palette
open scoped Topology unitInterval

universe u v w
variable {n : ℕ} {Ω : Type u} [MeasurableSpace Ω]
variable {ι : Type v} {C : ι → Type w}
  [Fintype ι] [Nonempty ι] [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]

attribute [local instance] Classical.propDecidable

/-- After the actual zero classes have been identified, their complement
with its normalized conditional measure is genuinely `F`-free. -/
theorem residual_homDensity_zero
    (F : ∀ i, KGraph (n+3) (C i)) (hF : ∀ i, (F i).edges.Nonempty)
    (q : ℕ) (hq : forbiddenThreshold (n+3) C ≤ q)
    (W : Hypergraphon (n+3) Ω) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hH : W.homDensity μ (forbiddenGraph F hF (by omega) q hq) = 0)
    (hext : W.edgeDensity μ =
      OrdinaryDensity.density (fun _ : Unit => forbiddenGraph F hF (by omega) q hq))
    (A : Fin q → Set Ω) (hA : ∀ i, MeasurableSet (A i)) (hpos : ∀ i, 0 < μ (A i))
    (hdisj : Pairwise (fun i j => Disjoint (A i) (A j)))
    (hzero : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ,
      W.pairKernel μ x y = 0 ↔ ∃ i, x ∈ A i ∧ y ∈ A i)
    (hstation : ∀ᵐ p : (Ω × Ω) × I ∂(μ.prod μ).prod (volume : Measure I),
      W.conditionalPairDensity μ p.1.1 p.1.2 p.2 = W.pairKernel μ p.1.1 p.1.2)
    {center : ℝ} (hc : center ∈ Ioo (0 : ℝ) 1)
    (hslope : phiObjectiveSlope q (n+3) (OrdinaryDensity.density F) center = 0)
    (hmasses : ∀ i, μ.real (A i) = center / q) (i : ι) :
    W.homDensity μ[|zeroClassResidual A] (F i) = 0 := by
  let : DecidableEq (Fin q) := fun a b => Classical.propDecidable (a=b)
  have hnum := proposition_2_3.{v, w, 0} F hF (by omega) q hq
  have hqpos : 0 < q := by have := hnum.1; omega
  have hthreshold : (n+1)*(n+2) < q := by
    simpa only [show n+3-1 = n+2 by omega, show n+3-2 = n+1 by omega, Nat.mul_comm]
      using hnum.2.1
  have hβ : W.edgeDensity μ = phi q (n+3) (OrdinaryDensity.density F) :=
    hext.trans hnum.2.2.2.2.2.1
  have hRmass := zeroClassResidual_mass hqpos μ A hA hdisj hmasses
  have hR : μ (zeroClassResidual A) ≠ 0 := by
    intro hh
    have hz : μ.real (zeroClassResidual A) = 0 := by simp [measureReal_def, hh]
    rw [hRmass] at hz
    linarith only [hz, hc.2]
  let S : Finset (Fin q) := Finset.univ
  let N := zeroClassResidualCount μ A
  have hN (j : ℕ) : N j = j+1 := by simp only [N, zeroClassResidualCount, ite_eq_right hR]
  have hS (j : ℕ) : 0 < μ.real (zeroClassTruncation A S) := by
    rw [zeroClassTruncation_univ, probReal_univ]
    norm_num
  have hmass : Tendsto (fun _ : ℕ => μ.real (zeroClassTruncation A S)) atTop (𝓝 1) := by
    simp only [S, zeroClassTruncation_univ, probReal_univ]
    exact tendsto_const_nhds
  let m := Fintype.card (C i)
  let ν (j : ℕ) := zeroClassSampleLaw μ A S (N (j+m))
  let weights (j : ℕ) := zeroClassSampleWeight μ A S (N (j+m))
  let X (j : ℕ) := SampleSpace (n+3) (S ⊕ Fin (N (j+m))) Ω
  let score (j : ℕ) := W.zeroClassSampleScore μ A S (N (j+m))
  let : ∀ j v, IsProbabilityMeasure (ν j v) := fun j =>
    zeroClassSampleLaw_probability μ A S (N (j+m)) hpos
      (zeroClassResidualCount_nonzero_imp μ A (j+m))
  let block (j : ℕ) : C i ↪ S ⊕ Fin (N (j+m)) :=
    ((Fintype.equivFin (C i)).toEmbedding.trans
      (Fin.castLEEmb (by rw [hN]; change m ≤ j+m+1; omega))).trans Function.Embedding.inr
  let test (j : ℕ) := W.homMapIndicator (F i) (block j)
  let gap := rootOmissionGap q n center (center / q)
  let threshold := catalogueGamma (n+3) q + ((n+3).choose 2 : ℝ) / ((q^2 : ℕ) : ℝ)
  let a := max threshold (W.edgeDensity μ - gap)
  have hw : 0 < center / (q : ℝ) := div_pos hc.1 (Nat.cast_pos.mpr hqpos)
  have hgap : 0 < gap := rootOmissionGap_pos hnum.1 hthreshold hc hw
  have ha : a < W.edgeDensity μ := max_lt
    (by rw [hext]; exact transversal_threshold_lt_density F hF q hq) (by linarith only [hgap])
  have hupper (j : ℕ) : ∀ᵐ x ∂sampleMeasureWith (ν j), score j x ≤ W.edgeDensity μ :=
    ae_zeroClassSample_le_extremal F hF q hq W μ hH hext A hA hpos hdisj S (j+m) (hS (j+m))
  have hmean : Tendsto (fun j => ∫ x, score j x ∂sampleMeasureWith (ν j)) atTop
      (𝓝 (W.edgeDensity μ)) :=
    (W.tendsto_zeroClassSample_firstMoment μ A hA hpos hdisj hzero (fun _ => S) hS hmass).comp
      (tendsto_add_atTop_nat m)
  have hvanish (j : ℕ) : ∀ᵐ x ∂sampleMeasureWith (ν j), a < score j x → test j x = 0 := by
    filter_upwards [ae_zeroClassSample_rootClass_above_threshold F hF q hq W μ hH
      A hA hpos hdisj hzero hstation S (j+m) (hS (j+m))] with x hx
    intro hscore
    have hroot := hx ((le_max_left _ _).trans_lt hscore)
    have hg : phi q (n+3) (OrdinaryDensity.density F) -
        weightedValue (W.sampleGraph x).toPalette (weights j) < gap := by
      have hh := (le_max_right threshold (W.edgeDensity μ-gap)).trans_lt hscore
      change W.edgeDensity μ - gap < score j x at hh
      rw [← hβ]
      exact sub_lt_comm.mp hh
    apply W.homMapIndicator_zero_of_heavy_rootClass F hF hnum.1 hthreshold hc hslope hw
      (by simp [S]) x (weights j)
      (zeroClassSampleWeight_probability μ A hA hdisj S (N (j+m)) (hS (j+m))
        (zeroClassResidualCount_eq_zero_imp μ A (j+m)))
      (fun l => ?_) hroot hg i (block j) (fun v => ⟨_, rfl⟩)
    change center / (q : ℝ) ≤ zeroClassSampleWeight μ A Finset.univ (N (j+m)) (Sum.inl l)
    rw [zeroClassSampleWeight_univ_inl, hmasses]
  exact Sampling.eq_zero_of_const_test_mean_and_high_score X
    (fun j => sampleMeasureWith (ν j)) score test
    (fun j => W.measurable_weightedValue_sample (weights j))
    (fun j => W.integrable_weightedValue_sample_with (weights j) (ν j))
    hupper hmean ha (W.homDensity_nonneg _ _)
    (fun j => W.integrable_homMapIndicator_with (F i) (block j) (ν j))
    (fun j x => (W.homMapIndicator_range (F i) (block j) x).2) hvanish
    (fun j => W.integral_homMapIndicator_injective_const_law (F i) (block j) (ν j)
      μ[|zeroClassResidual A] (fun _ => rfl))

end SingletonTransfer.Structure.Hypergraphon
