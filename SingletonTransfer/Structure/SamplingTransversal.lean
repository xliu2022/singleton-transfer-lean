module

public import SingletonTransfer.Structure.SamplingTransversalMoment
public import SingletonTransfer.Structure.SamplingEvents
public import SingletonTransfer.Structure.SamplingRealizations

/-! # The transversal sampling lemma for the manuscript's forbidden graph -/

@[expose] public section

noncomputable section
set_option maxHeartbeats 1000000
namespace SingletonTransfer.Structure.Hypergraphon

open MeasureTheory Sampling Filter Set Palette
open scoped Topology unitInterval

universe u v w z
variable {n : ℕ} {Ω : Type u} [MeasurableSpace Ω]
variable {J : Type v} [Countable J]
variable {ι : Type w} {C : ι → Type z}
  [Fintype ι] [Nonempty ι] [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]

attribute [local instance] Classical.propDecidable

/-- The deterministic ambient implication holds for the explicitly
constructed conditional class laws, including the shared pair coordinates. -/
theorem ae_zeroClassSample_rootClass_above_threshold
    (F : ∀ i, KGraph (n+3) (C i)) (hF : ∀ i, (F i).edges.Nonempty)
    (q : ℕ) (hq : forbiddenThreshold (n+3) C ≤ q)
    (W : Hypergraphon (n+3) Ω) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hH : W.homDensity μ (forbiddenGraph F hF (by omega) q hq) = 0)
    (A : J → Set Ω) (hA : ∀ i, MeasurableSet (A i)) (hpos : ∀ i, 0 < μ (A i))
    (hdisj : Pairwise (fun i j => Disjoint (A i) (A j)))
    (hzero : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ,
      W.pairKernel μ x y = 0 ↔ ∃ i, x ∈ A i ∧ y ∈ A i)
    (hstation : ∀ᵐ p : (Ω × Ω) × I ∂(μ.prod μ).prod (volume : Measure I),
      W.conditionalPairDensity μ p.1.1 p.1.2 p.2 = W.pairKernel μ p.1.1 p.1.2)
    (S : Finset J) (j : ℕ) (hS : 0 < μ.real (zeroClassTruncation A S)) :
    ∀ᵐ x ∂sampleMeasureWith (zeroClassSampleLaw μ A S (zeroClassResidualCount μ A j)),
      catalogueGamma (n+3) q + ((n+3).choose 2 : ℝ) / ((q^2 : ℕ) : ℝ) <
        W.zeroClassSampleScore μ A S (zeroClassResidualCount μ A j) x →
      RootClass (fun i => (F i).toPalette) q (W.sampleGraph x).toPalette := by
  let N := zeroClassResidualCount μ A j
  let : ∀ v, IsProbabilityMeasure (zeroClassSampleLaw μ A S N v) :=
    zeroClassSampleLaw_probability μ A S N hpos (zeroClassResidualCount_nonzero_imp μ A j)
  have hpairs := W.ae_zeroClassSample_pair_positive μ A hA hdisj hzero hstation S N
  have hw := zeroClassSampleWeight_probability μ A hA hdisj S N hS
      (zeroClassResidualCount_eq_zero_imp μ A j)
  have hresult := ambient_sampling (n := n) (V := S ⊕ Fin N) F hF q hq W μ hH
    (zeroClassSampleLaw μ A S N)
    (zeroClassSampleLaw_absolutelyContinuous μ A S N)
    hpairs (zeroClassSampleWeight μ A S N) hw
  exact hresult

/-- The catalogue threshold lies strictly below the actual singleton
extremal density, with the precise numerical parameters of Proposition 2.3. -/
theorem transversal_threshold_lt_density
    (F : ∀ i, KGraph (n+3) (C i)) (hF : ∀ i, (F i).edges.Nonempty)
    (q : ℕ) (hq : forbiddenThreshold (n+3) C ≤ q) :
    catalogueGamma (n+3) q + ((n+3).choose 2 : ℝ) / ((q^2 : ℕ) : ℝ) <
      OrdinaryDensity.density (fun _ : Unit => forbiddenGraph F hF (by omega) q hq) := by
  have hnum := proposition_2_3.{w, z, 0} F hF (by omega) q hq
  rw [hnum.2.2.2.2.2.1]
  have hgap := catalogue_gap (C := C) (by omega : 3 ≤ n+3) hq
  have hmono := phi_mono q (n+3) (OrdinaryDensity.density_nonneg hF)
  linarith only [hgap, hmono]

/-- Every conditional transversal score obeys the genuine extremal upper bound. -/
theorem ae_zeroClassSample_le_extremal
    (F : ∀ i, KGraph (n+3) (C i)) (hF : ∀ i, (F i).edges.Nonempty)
    (q : ℕ) (hq : forbiddenThreshold (n+3) C ≤ q)
    (W : Hypergraphon (n+3) Ω) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hH : W.homDensity μ (forbiddenGraph F hF (by omega) q hq) = 0)
    (hext : W.edgeDensity μ =
      OrdinaryDensity.density (fun _ : Unit => forbiddenGraph F hF (by omega) q hq))
    (A : J → Set Ω) (hA : ∀ i, MeasurableSet (A i)) (hpos : ∀ i, 0 < μ (A i))
    (hdisj : Pairwise (fun i j => Disjoint (A i) (A j)))
    (S : Finset J) (j : ℕ) (hS : 0 < μ.real (zeroClassTruncation A S)) :
    ∀ᵐ x ∂sampleMeasureWith (zeroClassSampleLaw μ A S (zeroClassResidualCount μ A j)),
      W.zeroClassSampleScore μ A S (zeroClassResidualCount μ A j) x ≤ W.edgeDensity μ := by
  let N := zeroClassResidualCount μ A j
  let : ∀ v, IsProbabilityMeasure (zeroClassSampleLaw μ A S N v) :=
    zeroClassSampleLaw_probability μ A S N hpos (zeroClassResidualCount_nonzero_imp μ A j)
  rw [hext]
  exact W.ae_weightedValue_sample_le_density
    (fun _ : Unit => forbiddenGraph F hF (by omega) q hq)
    (fun _ => (proposition_2_3.{w, z, 0} F hF (by omega) q hq).2.2.2.2.1) μ (fun _ => hH)
    (zeroClassSampleLaw μ A S N) (zeroClassSampleLaw_absolutelyContinuous μ A S N)
    (zeroClassSampleWeight μ A S N)
    (zeroClassSampleWeight_probability μ A hA hdisj S N hS
      (zeroClassResidualCount_eq_zero_imp μ A j))

/-- Lemma 3.5: the actual weighted score converges in `L¹`, and the actual
probability of the root class tends to one. -/
theorem zeroClassSample_convergence
    (F : ∀ i, KGraph (n+3) (C i)) (hF : ∀ i, (F i).edges.Nonempty)
    (q : ℕ) (hq : forbiddenThreshold (n+3) C ≤ q)
    (W : Hypergraphon (n+3) Ω) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hH : W.homDensity μ (forbiddenGraph F hF (by omega) q hq) = 0)
    (hext : W.edgeDensity μ =
      OrdinaryDensity.density (fun _ : Unit => forbiddenGraph F hF (by omega) q hq))
    (A : J → Set Ω) (hA : ∀ i, MeasurableSet (A i)) (hpos : ∀ i, 0 < μ (A i))
    (hdisj : Pairwise (fun i j => Disjoint (A i) (A j)))
    (hzero : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ,
      W.pairKernel μ x y = 0 ↔ ∃ i, x ∈ A i ∧ y ∈ A i)
    (hstation : ∀ᵐ p : (Ω × Ω) × I ∂(μ.prod μ).prod (volume : Measure I),
      W.conditionalPairDensity μ p.1.1 p.1.2 p.2 = W.pairKernel μ p.1.1 p.1.2)
    (S : ℕ → Finset J) (hS : ∀ j, 0 < μ.real (zeroClassTruncation A (S j)))
    (hmass : Tendsto (fun j => μ.real (zeroClassTruncation A (S j))) atTop (𝓝 1)) :
    (Tendsto (fun j => ∫ x,
      |W.zeroClassSampleScore μ A (S j) (zeroClassResidualCount μ A j) x - W.edgeDensity μ|
      ∂sampleMeasureWith (zeroClassSampleLaw μ A (S j) (zeroClassResidualCount μ A j)))
      atTop (𝓝 0)) ∧
    Tendsto (fun j => (sampleMeasureWith
      (zeroClassSampleLaw μ A (S j) (zeroClassResidualCount μ A j))).real
      {x | RootClass (fun i => (F i).toPalette) q (W.sampleGraph x).toPalette})
      atTop (𝓝 1) := by
  let N := zeroClassResidualCount μ A
  let ν (j : ℕ) := zeroClassSampleLaw μ A (S j) (N j)
  let score (j : ℕ) := W.zeroClassSampleScore μ A (S j) (N j)
  let : ∀ j v, IsProbabilityMeasure (ν j v) := fun j =>
    zeroClassSampleLaw_probability μ A (S j) (N j) hpos (zeroClassResidualCount_nonzero_imp μ A j)
  have hi (j : ℕ) : Integrable (score j) (sampleMeasureWith (ν j)) :=
    W.integrable_weightedValue_sample_with (zeroClassSampleWeight μ A (S j) (N j)) (ν j)
  have hb := fun j => ae_zeroClassSample_le_extremal F hF q hq W μ hH hext A hA hpos
    hdisj (S j) j (hS j)
  have hm := W.tendsto_zeroClassSample_firstMoment μ A hA hpos hdisj hzero S hS hmass
  let X (j : ℕ) := SampleSpace (n+3) (S j ⊕ Fin (N j)) Ω
  refine ⟨Sampling.tendsto_integral_abs_sub_of_ae_le X (fun j => sampleMeasureWith (ν j))
    score hi hb hm, ?_⟩
  apply Sampling.tendsto_measureReal_success_one X (fun j => sampleMeasureWith (ν j)) score
    (fun j => W.measurable_weightedValue_sample (zeroClassSampleWeight μ A (S j) (N j)))
    hi hb hm (by rw [hext]; exact transversal_threshold_lt_density F hF q hq)
    (fun j => {x | RootClass (fun i => (F i).toPalette) q (W.sampleGraph x).toPalette})
  · exact fun _ => W.measurableSet_sampleGraph_property
      (fun Q => RootClass (fun i => (F i).toPalette) q Q.toPalette)
  · exact fun j => ae_zeroClassSample_rootClass_above_threshold F hF q hq W μ hH
      A hA hpos hdisj hzero hstation (S j) j (hS j)

/-- The finite witnesses used to identify the zero classes are genuine
realizations of the independent conditional sampling law. -/
theorem exists_zeroClassSample_near_extremal
    (F : ∀ i, KGraph (n+3) (C i)) (hF : ∀ i, (F i).edges.Nonempty)
    (q : ℕ) (hq : forbiddenThreshold (n+3) C ≤ q)
    (W : Hypergraphon (n+3) Ω) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hH : W.homDensity μ (forbiddenGraph F hF (by omega) q hq) = 0)
    (hext : W.edgeDensity μ =
      OrdinaryDensity.density (fun _ : Unit => forbiddenGraph F hF (by omega) q hq))
    (A : J → Set Ω) (hA : ∀ i, MeasurableSet (A i)) (hpos : ∀ i, 0 < μ (A i))
    (hdisj : Pairwise (fun i j => Disjoint (A i) (A j)))
    (hzero : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ,
      W.pairKernel μ x y = 0 ↔ ∃ i, x ∈ A i ∧ y ∈ A i)
    (hstation : ∀ᵐ p : (Ω × Ω) × I ∂(μ.prod μ).prod (volume : Measure I),
      W.conditionalPairDensity μ p.1.1 p.1.2 p.2 = W.pairKernel μ p.1.1 p.1.2)
    (S : ℕ → Finset J) (hS : ∀ j, 0 < μ.real (zeroClassTruncation A (S j)))
    (hmass : Tendsto (fun j => μ.real (zeroClassTruncation A (S j))) atTop (𝓝 1)) :
    ∃ M : ℕ, ∃ x : (j : ℕ) → SampleSpace (n+3)
        (S (j+M) ⊕ Fin (zeroClassResidualCount μ A (j+M))) Ω,
      (∀ j, RootClass (fun i => (F i).toPalette) q (W.sampleGraph (x j)).toPalette) ∧
      Tendsto (fun j => W.zeroClassSampleScore μ A (S (j+M))
        (zeroClassResidualCount μ A (j+M)) (x j)) atTop (𝓝 (W.edgeDensity μ)) := by
  let N := zeroClassResidualCount μ A
  let ν (j : ℕ) := zeroClassSampleLaw μ A (S j) (N j)
  let score (j : ℕ) := W.zeroClassSampleScore μ A (S j) (N j)
  let : ∀ j v, IsProbabilityMeasure (ν j v) := fun j =>
    zeroClassSampleLaw_probability μ A (S j) (N j) hpos (zeroClassResidualCount_nonzero_imp μ A j)
  obtain ⟨M, x, hx, hlim⟩ := Sampling.exists_near_extremal_realizations
    (fun j => SampleSpace (n+3) (S j ⊕ Fin (N j)) Ω) (fun j => sampleMeasureWith (ν j)) score
    (fun j => W.integrable_weightedValue_sample_with (zeroClassSampleWeight μ A (S j) (N j)) (ν j))
    (fun j => ae_zeroClassSample_le_extremal F hF q hq W μ hH hext A hA hpos hdisj (S j) j (hS j))
    (W.tendsto_zeroClassSample_firstMoment μ A hA hpos hdisj hzero S hS hmass)
    (by rw [hext]; exact transversal_threshold_lt_density F hF q hq)
    (fun _ _ => True)
    (fun _ x => RootClass (fun i => (F i).toPalette) q (W.sampleGraph x).toPalette)
    (fun _ => Filter.Eventually.of_forall (fun _ => trivial))
    (fun j => ae_zeroClassSample_rootClass_above_threshold F hF q hq W μ hH
      A hA hpos hdisj hzero hstation (S j) j (hS j))
  exact ⟨M, x, fun j => (hx j).2, hlim⟩

end SingletonTransfer.Structure.Hypergraphon
