module

public import SingletonTransfer.Structure.StationarityPairFreeness
public import SingletonTransfer.Structure.StationarityVariations

/-! # Exact density of the hypergraphon realizing a pair-law perturbation -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.Hypergraphon

open MeasureTheory Function Stationarity
open scoped unitInterval ENNReal BigOperators

universe u v
variable {k : ℕ} {Ω : Type u} [MeasurableSpace Ω]
variable {V : Type v} [Fintype V] [DecidableEq V]

/-- The perturbation acts on pair faces; all larger faces have zero perturbation. -/
def pairFacePerturbation (a : Ω → Ω → I → ℝ) (x : V → Ω) (s : AuxFace k V) (u : I) : ℝ :=
  if h : s.val.card = 2 then
    a (x (edgeEmbedding ⟨s.val, h⟩ 0)) (x (edgeEmbedding ⟨s.val, h⟩ 1)) u else 0

omit [Fintype V] [DecidableEq V] in
@[fun_prop]
theorem measurable_pairFacePerturbation (a : Ω → Ω → I → ℝ)
    (ha : Measurable (fun p : (Ω × Ω) × I => a p.1.1 p.1.2 p.2)) (s : AuxFace k V) :
    Measurable (fun p : (V → Ω) × I => pairFacePerturbation a p.1 s p.2) := by
  by_cases hs : s.val.card = 2
  · simp only [pairFacePerturbation, dite_eq_left hs]
    simpa only [Function.comp_def] using ha.comp
      (show Measurable (fun p : (V → Ω) × I =>
        ((p.1 (edgeEmbedding ⟨s.val, hs⟩ 0), p.1 (edgeEmbedding ⟨s.val, hs⟩ 1)), p.2)) from by fun_prop)
  · simp only [pairFacePerturbation, dite_eq_right hs]
    exact measurable_const

omit [Fintype V] [DecidableEq V] [MeasurableSpace Ω] in
theorem pairFacePerturbation_norm_le_one (a : Ω → Ω → I → ℝ)
    (ha : ∀ x y u, ‖a x y u‖ ≤ 1) (x : V → Ω) (s : AuxFace k V) (u : I) :
    ‖pairFacePerturbation a x s u‖ ≤ 1 := by
  by_cases hs : s.val.card = 2
  · simpa only [pairFacePerturbation, dite_eq_left hs] using ha (x (edgeEmbedding ⟨s.val, hs⟩ 0))
      (x (edgeEmbedding ⟨s.val, hs⟩ 1)) u
  · simp only [pairFacePerturbation, dite_eq_right hs, norm_zero, zero_le_one]

/-- Every bounded measurable hypergraphon has an integrable value on its edge-coordinate law. -/
theorem integrable_value (W : Hypergraphon k Ω) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    Integrable W.value (coordinateMeasure μ) := by
  apply (integrable_const (1 : ℝ)).mono' W.measurable_value.aestronglyMeasurable
  exact ae_of_all _ fun x => by simpa [abs_of_nonneg (W.nonneg x)] using W.le_one x

/-- Conditional on the vertices, the exact push-forward laws give the full product-density formula. -/
theorem integral_pairTransform_fibre (W : Hypergraphon k Ω) (T : PairSampler Ω)
    (a : Ω → Ω → I → ℝ)
    (ham : Measurable (fun p : (Ω × Ω) × I => a p.1.1 p.1.2 p.2))
    (hab : ∀ x y u, ‖a x y u‖ ≤ 1) (t : ℝ) (ht : |t| ≤ 1)
    (hT : ∀ x y, (volume : Measure I).map (T.value x y) = linearTilt volume (a x y) t)
    (x : Fin k → Ω) :
    (∫ z : AuxFace k (Fin k) → I, (W.pairTransform T).value (x, z)
      ∂Measure.pi (fun _ => (volume : Measure I))) =
    ∫ z : AuxFace k (Fin k) → I,
      W.value (x, z) * ∏ s, (1 + t * pairFacePerturbation a x s (z s))
        ∂Measure.pi (fun _ => (volume : Measure I)) := by
  let J := AuxFace k (Fin k)
  let d : J → I → ℝ≥0∞ := fun s u => ENNReal.ofReal (1 + t * pairFacePerturbation a x s u)
  have hd (s : J) : Measurable (d s) := by
    have hm := (measurable_pairFacePerturbation a ham s).comp
      ((show Measurable (fun _ : I => x) from measurable_const).prodMk measurable_id)
    exact (measurable_const.add (measurable_const.mul hm)).ennreal_ofReal
  have hn (s : J) (u : I) : 0 ≤ 1 + t * pairFacePerturbation a x s u :=
    linearTilt_nonneg_of_abs_le (by norm_num : (0 : ℝ) < 1)
      (fun u => pairFacePerturbation_norm_le_one a hab x s u) (by simpa using ht) u
  have hface (s : J) : (volume : Measure I).map (T.faceMap x s) = volume.withDensity (d s) := by
    by_cases hs : s.val.card = 2
    · rw [T.faceMap_eq_of_card_two x s hs, hT]
      congr 1
      funext u
      simp only [pairFacePerturbation, dite_eq_left hs]
    · rw [T.faceMap_eq_of_card_ne_two x s hs, Measure.map_id]
      have hd1 : d s = 1 := by
        funext u
        simp only [d, pairFacePerturbation, dite_eq_right hs, mul_zero, add_zero, ENNReal.ofReal_one, Pi.one_apply]
      rw [hd1, withDensity_one]
  let _ (s : J) : IsProbabilityMeasure (volume.withDensity (d s)) := by
    rw [← hface s]
    infer_instance
  have hm : Measurable (fun z : J → I => fun s => T.faceMap x s (z s)) :=
    Measurable.of_eval (fun s => (T.measurable_faceMap x s).comp (measurable_pi_apply s))
  have hWm : Measurable (fun z : J → I => W.value (x, z)) :=
    W.measurable_value.comp (measurable_const.prodMk measurable_id)
  have he := integral_map_of_stronglyMeasurable
    (μ := Measure.pi (fun _ : J => (volume : Measure I))) hm hWm.stronglyMeasurable
  rw [Measure.pi_map_pi (fun s => (T.measurable_faceMap x s).aemeasurable)] at he
  simp_rw [hface] at he
  rw [Stationarity.pi_withDensity (fun _ : J => (volume : Measure I)) d hd,
    integral_withDensity_eq_integral_toReal_smul] at he
  · simp only [ENNReal.toReal_prod, d, ENNReal.toReal_ofReal (hn _ _), smul_eq_mul] at he
    have hmul : (fun z : J → I => (∏ s, (1 + t * pairFacePerturbation a x s (z s))) * W.value (x, z)) =
        (fun z => W.value (x, z) * ∏ s, (1 + t * pairFacePerturbation a x s (z s))) := by
      funext z
      exact mul_comm _ _
    rw [hmul] at he
    exact he.symm
  · exact Finset.measurable_prod Finset.univ (fun s _ => (hd s).comp (measurable_pi_apply s))
  · exact ae_of_all _ fun _ => ENNReal.prod_lt_top (fun _ _ => ENNReal.ofReal_lt_top)

/-- The edge density is the genuine finite multiplicative variation integral. -/
theorem edgeDensity_pairTransform_eq_tiltedExpectation (W : Hypergraphon k Ω) (T : PairSampler Ω)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (a : Ω → Ω → I → ℝ)
    (ham : Measurable (fun p : (Ω × Ω) × I => a p.1.1 p.1.2 p.2))
    (hab : ∀ x y u, ‖a x y u‖ ≤ 1) (t : ℝ) (ht : |t| ≤ 1)
    (hT : ∀ x y, (volume : Measure I).map (T.value x y) = linearTilt volume (a x y) t) :
    (W.pairTransform T).edgeDensity μ =
      tiltedExpectation (coordinateMeasure μ) W.value
        (fun s : AuxFace k (Fin k) => fun x => pairFacePerturbation a x.1 s (x.2 s)) t := by
  have hm (s : AuxFace k (Fin k)) : Measurable (fun x : Coordinates k (Fin k) Ω =>
      pairFacePerturbation a x.1 s (x.2 s)) :=
    (measurable_pairFacePerturbation a ham s).comp
      (measurable_fst.prodMk ((measurable_pi_apply s).comp measurable_snd))
  have hb (s : AuxFace k (Fin k)) (x : Coordinates k (Fin k) Ω) :
      ‖1 + t * pairFacePerturbation a x.1 s (x.2 s)‖ ≤ 1 + |t| := by
    calc
      _ ≤ ‖(1 : ℝ)‖ + ‖t * pairFacePerturbation a x.1 s (x.2 s)‖ := norm_add_le _ _
      _ ≤ 1 + |t| * 1 := by
        rw [norm_mul, Real.norm_eq_abs t, norm_one]
        gcongr
        exact pairFacePerturbation_norm_le_one a hab x.1 s (x.2 s)
      _ = 1 + |t| := by ring
  have hi := integrable_mixedMoment_of_bounded (coordinateMeasure (k := k) (V := Fin k) μ)
    W.value (fun s : AuxFace k (Fin k) => fun x => 1 + t * pairFacePerturbation a x.1 s (x.2 s))
    W.measurable_value (fun s => measurable_const.add (measurable_const.mul (hm s)))
    (C := 1) (M := 1 + |t|) (by norm_num)
    (fun x => by simpa [abs_of_nonneg (W.nonneg x)] using W.le_one x) hb Finset.univ
  unfold edgeDensity tiltedExpectation
  unfold coordinateMeasure at hi ⊢
  rw [integral_prod _ ((W.pairTransform T).integrable_value μ), integral_prod _ hi]
  exact integral_congr_ae (ae_of_all _ (W.integral_pairTransform_fibre T a ham hab t ht hT))

end SingletonTransfer.Structure.Hypergraphon
