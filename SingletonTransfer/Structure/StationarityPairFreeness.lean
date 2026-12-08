module

public import SingletonTransfer.Structure.HypergraphonPairTransform
public import SingletonTransfer.Structure.StationarityQuasiProduct

/-! # Absolutely continuous pair resampling preserves every vanishing density -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.Hypergraphon

open MeasureTheory Function Stationarity
open scoped unitInterval

universe u v
variable {k : ℕ} {Ω : Type u} [MeasurableSpace Ω]
variable {V : Type v} [Fintype V] [DecidableEq V]

/-- The one-coordinate transformation conditional on all vertex values. -/
def PairSampler.faceMap (T : PairSampler Ω) (x : V → Ω) (s : AuxFace k V) (u : I) : I :=
  if h : s.val.card = 2 then
    T.value (x (edgeEmbedding ⟨s.val, h⟩ 0)) (x (edgeEmbedding ⟨s.val, h⟩ 1)) u else u

omit [Fintype V] [DecidableEq V] in
theorem PairSampler.faceMap_eq_of_card_two (T : PairSampler Ω) (x : V → Ω) (s : AuxFace k V)
    (h : s.val.card = 2) :
    T.faceMap x s = T.value (x (edgeEmbedding ⟨s.val, h⟩ 0)) (x (edgeEmbedding ⟨s.val, h⟩ 1)) := by
  funext u
  simp only [PairSampler.faceMap, dite_eq_left h]

omit [Fintype V] [DecidableEq V] in
theorem PairSampler.faceMap_eq_of_card_ne_two (T : PairSampler Ω) (x : V → Ω) (s : AuxFace k V)
    (h : s.val.card ≠ 2) : T.faceMap x s = id := by
  funext u
  simp only [PairSampler.faceMap, dite_eq_right h, id_eq]

omit [Fintype V] [DecidableEq V] in
@[fun_prop]
theorem PairSampler.measurable_faceMap (T : PairSampler Ω) (x : V → Ω) (s : AuxFace k V) :
    Measurable (T.faceMap x s) := by
  by_cases hs : s.val.card = 2
  · rw [T.faceMap_eq_of_card_two x s hs]
    simpa only [Function.comp_def, id_eq] using T.measurable_value.comp
      ((show Measurable (fun _ : I => (x (edgeEmbedding ⟨s.val, hs⟩ 0),
        x (edgeEmbedding ⟨s.val, hs⟩ 1))) from measurable_const).prodMk measurable_id)
  · rw [T.faceMap_eq_of_card_ne_two x s hs]
    exact measurable_id

/-- Conditional on the vertices, independent pair-coordinate laws remain absolutely continuous. -/
theorem PairSampler.quasiMeasurePreserving_faces (T : PairSampler Ω)
    (hAC : ∀ x y, (volume : Measure I).map (T.value x y) ≪ volume) (x : V → Ω) :
    Measure.QuasiMeasurePreserving (fun a : AuxFace k V → I => fun s => T.faceMap x s (a s))
      (Measure.pi (fun _ : AuxFace k V => (volume : Measure I)))
      (Measure.pi (fun _ : AuxFace k V => (volume : Measure I))) := by
  refine ⟨Measurable.of_eval (fun s => (T.measurable_faceMap x s).comp (measurable_pi_apply s)), ?_⟩
  rw [Measure.pi_map_pi (fun s => (T.measurable_faceMap x s).aemeasurable)]
  apply Sampling.absolutelyContinuous_pi
  intro s
  by_cases hs : s.val.card = 2
  · rw [T.faceMap_eq_of_card_two x s hs]
    exact hAC _ _
  · rw [T.faceMap_eq_of_card_ne_two x s hs, Measure.map_id]

/-- The complete finite shared-coordinate law is absolutely continuous after pair resampling. -/
theorem PairSampler.quasiMeasurePreserving_transformCoordinates (T : PairSampler Ω)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hAC : ∀ x y, (volume : Measure I).map (T.value x y) ≪ volume) :
    Measure.QuasiMeasurePreserving (T.transformCoordinates (k := k) (V := V))
      (coordinateMeasure μ) (coordinateMeasure μ) := by
  exact quasiMeasurePreserving_keep_base (Measure.pi (fun _ : V => μ))
    (Measure.pi (fun _ : AuxFace k V => (volume : Measure I)))
    (fun p : Coordinates k V Ω => (T.transformCoordinates p).2)
    (measurable_snd.comp T.measurable_transformCoordinates)
    (T.quasiMeasurePreserving_faces hAC)

/-- Every forbidden zero density survives the actual quantile realization of an
absolutely continuous pair sampling law. -/
theorem homDensity_pairTransform_zero (W : Hypergraphon k Ω) (T : PairSampler Ω)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hAC : ∀ x y, (volume : Measure I).map (T.value x y) ≪ volume)
    (G : KGraph k V) (hzero : W.homDensity μ G = 0) :
    (W.pairTransform T).homDensity μ G = 0 := by
  have heq : W.homIntegrand G =ᵐ[coordinateMeasure μ] 0 :=
    (integral_eq_zero_iff_of_nonneg (W.homIntegrand_nonneg G) (W.integrable_homIntegrand G μ)).mp hzero
  have hnew := (T.quasiMeasurePreserving_transformCoordinates μ hAC).ae_eq_comp heq
  apply integral_eq_zero_of_ae
  filter_upwards [hnew] with x hx
  simpa only [Function.comp_def, Pi.zero_apply, W.homIntegrand_pairTransform T G] using hx

end SingletonTransfer.Structure.Hypergraphon
