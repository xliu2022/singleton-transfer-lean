module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.AbsolutelyContinuous
public import Mathlib.Tactic

/-!
# Absolute continuity of finite coordinate sampling laws

Changing each of finitely many independent coordinate laws to an absolutely
continuous law preserves every null event in the joint sample space.
-/

@[expose] public section

namespace SingletonTransfer.Structure.Sampling

open MeasureTheory Set Filter

universe u v

/-- Absolute continuity is preserved by a finite dependent product, first
with coordinates numbered by `Fin n`. -/
theorem absolutelyContinuous_pi_fin (n : ℕ) {Y : Fin n → Type v}
    [∀ i, MeasurableSpace (Y i)] (μ ν : ∀ i, Measure (Y i))
    [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (ν i)]
    (h : ∀ i, μ i ≪ ν i) : Measure.pi μ ≪ Measure.pi ν := by
  induction n with
  | zero =>
    rw [Measure.pi_of_empty μ, Measure.pi_of_empty ν]
  | succ n ih =>
    have hrest := ih (fun i => μ ((0 : Fin (n + 1)).succAbove i))
      (fun i => ν ((0 : Fin (n + 1)).succAbove i)) (fun i => h _)
    have hprod := (h 0).prod hrest
    have hmμ := (measurePreserving_piFinSuccAbove μ 0).symm
    have hmν := (measurePreserving_piFinSuccAbove ν 0).symm
    have hmap := (MeasurableEquiv.piFinSuccAbove Y 0).symm.measurableEmbedding.absolutelyContinuous_map
      hprod
    rwa [hmμ.map_eq, hmν.map_eq] at hmap

/-- Absolute continuity of the joint law for any finite family of independent
coordinates. No assumption of an atomless coordinate law is needed. -/
theorem absolutelyContinuous_pi {I : Type u} [Fintype I] {Y : I → Type v}
    [∀ i, MeasurableSpace (Y i)] (μ ν : ∀ i, Measure (Y i))
    [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (ν i)]
    (h : ∀ i, μ i ≪ ν i) : Measure.pi μ ≪ Measure.pi ν := by
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  have hf := absolutelyContinuous_pi_fin (Fintype.card I)
    (fun i => μ (e i)) (fun i => ν (e i)) (fun i => h (e i))
  have hmap := (MeasurableEquiv.piCongrLeft Y e).measurableEmbedding.absolutelyContinuous_map hf
  rwa [(measurePreserving_piCongrLeft μ e).map_eq,
    (measurePreserving_piCongrLeft ν e).map_eq] at hmap

/-- An almost-sure assertion in the original finite product remains almost
sure after independent absolutely continuous changes of coordinate laws. -/
theorem ae_pi_of_absolutelyContinuous {I : Type u} [Fintype I] {Y : I → Type v}
    [∀ i, MeasurableSpace (Y i)] (μ ν : ∀ i, Measure (Y i))
    [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (ν i)]
    (h : ∀ i, μ i ≪ ν i) {P : (∀ i, Y i) → Prop}
    (hP : ∀ᵐ x ∂Measure.pi ν, P x) : ∀ᵐ x ∂Measure.pi μ, P x :=
  hP.filter_mono (absolutelyContinuous_pi μ ν h).ae_le

end SingletonTransfer.Structure.Sampling
