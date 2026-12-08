module

public import SingletonTransfer.Structure.SymmetricAnchorSampler
public import SingletonTransfer.Structure.InfiniteKernelSampling

/-!
# Actual sampling of the whole top layer from an already realized lower array

Top coordinates are the genuine `(k + 1)`-element subsets of the main natural
numbers. Each has a concrete bijective enumeration and its own coordinate of
an actual infinite product of uniform probability measures. The one symmetric
anchored sampler reads the corresponding finite restriction of the lower
array.

Exchangeability proves conditional independence and the required conditional
laws. The universal measure-determined construction identifies the symmetric
sampler with the genuine conditional-kernel sampler on one common full-measure
set of lower arrays. Consequently any actual realization of the lower law,
together with the fresh uniform product, realizes the entire joint law.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.ExchangeableArray

open MeasureTheory ProbabilityTheory Function
open scoped unitInterval ProbabilityTheory

variable {k : ℕ} {C : Type*}

/-- A concrete enumeration of one actual top-rank main vertex subset. -/
def mainTopEnumeration (e : {s : Finset ℕ // s.card = k + 1}) : Fin (k + 1) ↪ ℕ :=
  (Finset.equivFinOfCardEq e.property).symm.toEmbedding.trans
    (Function.Embedding.subtype (· ∈ e.val))

theorem mainTopEnumeration_image (e : {s : Finset ℕ // s.card = k + 1}) :
    Finset.univ.map (mainTopEnumeration e) = e.val := by
  ext n
  constructor
  · intro hn
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hn
    exact ((Finset.equivFinOfCardEq e.property).symm i).property
  · intro hn
    refine Finset.mem_map.mpr ⟨(Finset.equivFinOfCardEq e.property) ⟨n, hn⟩,
      Finset.mem_univ _, ?_⟩
    simp [mainTopEnumeration]

/-- Every top coordinate is an actual pure main source face, with no repetitions. -/
def mainTopFaceEmbedding : {s : Finset ℕ // s.card = k + 1} ↪
    topFaces (k + 1) (Set.range (@Sum.inl ℕ ℕ)) where
  toFun e := ⟨anchorFace (mainTopEnumeration e),
    (mem_main_top_iff _).mpr (anchorFace_isMainTopFace _)⟩
  inj' := by
    intro e d h
    apply Subtype.ext
    have hh := congrArg (fun a : topFaces (k + 1) (Set.range (@Sum.inl ℕ ℕ)) =>
      a.val.val.toLeft) h
    simpa only [anchorFace_toLeft, mainTopEnumeration_image] using hh

theorem mainTopFaceEmbedding_val (e : {s : Finset ℕ // s.card = k + 1}) :
    (mainTopFaceEmbedding e).val.val = e.val.disjSum ∅ := by
  change (Finset.univ.map (mainTopEnumeration e)).disjSum ∅ = _
  rw [mainTopEnumeration_image]

/-- Read all the actual pure main top colors, indexed by their vertex subsets. -/
def mainTopColors (x : Array (k + 1) (ℕ ⊕ ℕ) C) :
    {s : Finset ℕ // s.card = k + 1} → C :=
  fun e => anchorColor (mainTopEnumeration e) x

theorem mainTopColors_apply (x : Array (k + 1) (ℕ ⊕ ℕ) C)
    (e : {s : Finset ℕ // s.card = k + 1}) :
    mainTopColors x e = x (mainTopFaceEmbedding e).val := rfl

theorem measurable_mainTopColors [MeasurableSpace C] :
    Measurable (mainTopColors (k := k) (C := C)) :=
  .of_eval fun e => measurable_anchorColor (mainTopEnumeration e)

section Sampling

variable [MeasurableSpace C] [StandardBorelSpace C] [Nonempty C]
  (μ : Measure (Array (k + 1) (ℕ ⊕ ℕ) C)) [IsFiniteMeasure μ]

/-- One fresh independent uniform coordinate is used for each genuine top face. -/
def sampleMainTops (c0 : C)
    (p : Array k ℕ (Finset ℕ → C) × ({s : Finset ℕ // s.card = k + 1} → I)) :
    {s : Finset ℕ // s.card = k + 1} → C :=
  fun e => symmetricAnchorSampler μ c0 (relabel (mainTopEnumeration e) p.1) (p.2 e)

set_option maxHeartbeats 800000 in
theorem measurable_sampleMainTops (c0 : C) : Measurable (sampleMainTops μ c0) := by
  apply Measurable.of_eval
  intro e
  change Measurable (fun p : Array k ℕ (Finset ℕ → C) ×
    ({s : Finset ℕ // s.card = k + 1} → I) =>
      symmetricAnchorSampler μ c0 (relabel (mainTopEnumeration e) p.1) (p.2 e))
  have hbase : Measurable (fun p : Array k ℕ (Finset ℕ → C) ×
      ({s : Finset ℕ // s.card = k + 1} → I) => relabel (mainTopEnumeration e) p.1) :=
    (measurable_relabel (mainTopEnumeration e)).comp measurable_fst
  have hcoin : Measurable (fun p : Array k ℕ (Finset ℕ → C) ×
      ({s : Finset ℕ // s.card = k + 1} → I) => p.2 e) :=
    (measurable_pi_apply e).comp measurable_snd
  exact (measurable_symmetricAnchorSampler μ c0).comp (hbase.prodMk hcoin)

theorem measurable_jointSampleMainTops (c0 : C) :
    Measurable (fun p => (p.1, sampleMainTops μ c0 p)) :=
  measurable_fst.prodMk (measurable_sampleMainTops μ c0)

/-- Equal genuine conditional measures give pointwise equal uniform samplers
on a full-measure set of lower arrays. -/
theorem symmetricAnchorSampler_eq_condDistrib_ae (hμ : IsExchangeable μ) (c0 : C)
    (f : Fin (k + 1) ↪ ℕ) :
    ∀ᵐ y ∂μ.map (internalize c0), ∀ u : I,
      symmetricAnchorSampler μ c0 (relabel f y) u =
        UniversalKernelSampler.sampleKernel
          (condDistrib (anchorColor f) (internalize c0) μ) y u := by
  filter_upwards [symmetricAnchorSampler_map_global_ae μ hμ c0 f] with y hy
  have hκ : symmetricAnchorKernel μ c0 (relabel f y) =
      condDistrib (anchorColor f) (internalize c0) μ y :=
    (symmetricAnchorSampler_map μ c0 (relabel f y)).symm.trans hy
  intro u
  exact UniversalKernelSampler.sampleKernel_eq_of_measure_eq
    (symmetricAnchorKernel μ c0) (condDistrib (anchorColor f) (internalize c0) μ)
    (relabel f y) y hκ u

/-- Countability of the actual finite subsets gives one common full-measure
set on which the entire sampler agrees for every fresh uniform array. -/
theorem sampleMainTops_eq_condDistrib_ae (hμ : IsExchangeable μ) (c0 : C) :
    ∀ᵐ y ∂μ.map (internalize c0),
      ∀ u : {s : Finset ℕ // s.card = k + 1} → I,
        sampleMainTops μ c0 (y, u) =
          FiniteKernelSampling.sampleAll
            (fun e => condDistrib (anchorColor (mainTopEnumeration e)) (internalize c0) μ)
            (y, u) := by
  have hall := ae_all_iff.mpr (fun e : {s : Finset ℕ // s.card = k + 1} =>
    symmetricAnchorSampler_eq_condDistrib_ae μ hμ c0 (mainTopEnumeration e))
  filter_upwards [hall] with y hy
  intro u
  funext e
  exact hy e (u e)

omit [Nonempty C] in
/-- Conditional independence of the actual top colors follows from the
exchangeable-array theorem and the concrete injection of top faces. -/
theorem mainTopColors_conditionally_independent (hμ : IsExchangeable μ) (c0 : C) :
    iCondIndepFun (.comap (internalize c0) MeasurableSpace.pi)
      (measurable_internalize c0).comap_le
      (fun e : {s : Finset ℕ // s.card = k + 1} =>
        anchorColor (mainTopEnumeration e)) μ :=
  topFamily_conditionally_independent_internalize hμ c0 mainTopFaceEmbedding

/-- Any actual lower-stage realization, with the fresh infinite product
of uniforms, recovers the complete lower/top joint law of the original array. -/
theorem jointSampleMainTops_map_of_baseModel (hμ : IsExchangeable μ) (c0 : C)
    {Z : Type*} [MeasurableSpace Z] (ρ : Measure Z) [SFinite ρ]
    (F : Z → Array k ℕ (Finset ℕ → C)) (hF : Measurable F)
    (hmap : ρ.map F = μ.map (internalize c0)) :
    (ρ.prod (Measure.infinitePi
      (fun _ : {s : Finset ℕ // s.card = k + 1} => (volume : Measure I)))).map
      (fun p : Z × ({s : Finset ℕ // s.card = k + 1} → I) =>
        (F p.1, sampleMainTops μ c0 (F p.1, p.2))) =
      μ.map (fun x => (internalize c0 x, mainTopColors x)) := by
  have hmodel : ∀ᵐ z ∂ρ, ∀ u : {s : Finset ℕ // s.card = k + 1} → I,
      sampleMainTops μ c0 (F z, u) =
        FiniteKernelSampling.sampleAll
          (fun e => condDistrib (anchorColor (mainTopEnumeration e)) (internalize c0) μ)
          (F z, u) := by
    have hbase := sampleMainTops_eq_condDistrib_ae μ hμ c0
    rw [← hmap] at hbase
    exact ae_of_ae_map hF.aemeasurable hbase
  have hprod := (Measure.quasiMeasurePreserving_fst (μ := ρ)
    (ν := Measure.infinitePi
      (fun _ : {s : Finset ℕ // s.card = k + 1} => (volume : Measure I)))).ae hmodel
  calc
    _ = (ρ.prod (Measure.infinitePi
        (fun _ : {s : Finset ℕ // s.card = k + 1} => (volume : Measure I)))).map
        (fun p : Z × ({s : Finset ℕ // s.card = k + 1} → I) =>
          (F p.1, FiniteKernelSampling.sampleAll
            (fun e => condDistrib (anchorColor (mainTopEnumeration e)) (internalize c0) μ)
            (F p.1, p.2))) := by
      apply Measure.map_congr
      filter_upwards [hprod] with p hp
      exact congrArg (fun z => (F p.1, z)) (hp p.2)
    _ = _ := InfiniteKernelSampling.jointSampleAll_condDistrib_map_of_baseModel μ
      (fun e => anchorColor (mainTopEnumeration e)) (internalize c0)
      (fun e => measurable_anchorColor (mainTopEnumeration e)) (measurable_internalize c0)
      (mainTopColors_conditionally_independent μ hμ c0) ρ F hF hmap

/-- The full joint-law construction packaged as an actual measure-preserving map. -/
theorem measurePreserving_jointSampleMainTops_of_baseModel
    (hμ : IsExchangeable μ) (c0 : C)
    {Z : Type*} [MeasurableSpace Z] (ρ : Measure Z) [SFinite ρ]
    (F : Z → Array k ℕ (Finset ℕ → C)) (hF : Measurable F)
    (hmap : ρ.map F = μ.map (internalize c0)) :
    MeasurePreserving
      (fun p : Z × ({s : Finset ℕ // s.card = k + 1} → I) =>
        (F p.1, sampleMainTops μ c0 (F p.1, p.2)))
      (ρ.prod (Measure.infinitePi
        (fun _ : {s : Finset ℕ // s.card = k + 1} => (volume : Measure I))))
      (μ.map (fun x => (internalize c0 x, mainTopColors x))) :=
  ⟨(measurable_jointSampleMainTops μ c0).comp
      ((hF.comp measurable_fst).prodMk measurable_snd),
    jointSampleMainTops_map_of_baseModel μ hμ c0 ρ F hF hmap⟩

end Sampling

end SingletonTransfer.Structure.ExchangeableArray
