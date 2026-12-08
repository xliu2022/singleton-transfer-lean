module

public import SingletonTransfer.Structure.StationaritySamplingLaws

/-! # Absolute continuity of changes made conditionally on base coordinates -/

@[expose] public section

namespace SingletonTransfer.Structure.Stationarity

open MeasureTheory Filter Set

universe u v

/-- Keep the base coordinate and apply, in each fibre, an absolutely continuous measurable
transformation.  The resulting joint law is absolutely continuous to the original product. -/
theorem quasiMeasurePreserving_keep_base {X : Type u} {Y : Type v}
    [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) (ν : Measure Y) [SFinite ν]
    (T : X × Y → Y) (hT : Measurable T)
    (hAC : ∀ x, Measure.QuasiMeasurePreserving (fun y => T (x, y)) ν ν) :
    Measure.QuasiMeasurePreserving (fun p : X × Y => (p.1, T p)) (μ.prod ν) (μ.prod ν) := by
  classical
  have hm : Measurable (fun p : X × Y => (p.1, T p)) := measurable_fst.prodMk hT
  refine ⟨hm, Measure.AbsolutelyContinuous.mk fun s hs hzero => ?_⟩
  rw [Measure.map_apply hm hs]
  have ha : ∀ᵐ p : X × Y ∂μ.prod ν, p ∉ s := by
    rw [ae_iff]
    simpa using hzero
  have hsections := Measure.ae_ae_of_ae_prod ha
  have hb : ∀ᵐ p : X × Y ∂μ.prod ν, (p.1, T p) ∉ s := by
    apply (Measure.ae_prod_iff_ae_ae (hs.preimage hm).compl).mpr
    exact hsections.mono fun x hx => (hAC x).ae hx
  rw [ae_iff] at hb
  have he : {a : X × Y | ¬(a.1, T a) ∉ s} = (fun p : X × Y => (p.1, T p)) ⁻¹' s := by
    ext p
    simp
  rw [he] at hb
  exact hb

end SingletonTransfer.Structure.Stationarity
