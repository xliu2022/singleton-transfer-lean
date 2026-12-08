module

public import SingletonTransfer.Structure.FiniteZeroClassSampling
public import SingletonTransfer.Structure.SamplingDisjointLaws
public import SingletonTransfer.Structure.OptimalColoringRigidity

/-! # A positive actual extremal template anchor and the uniform zero classes -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Structure.Hypergraphon

open MeasureTheory ProbabilityTheory Sampling Palette KGraph Filter Set
open scoped unitInterval

attribute [local instance] Classical.propDecidable

universe u v
variable {ι : Type u} [Nonempty ι] {m : ℕ}
variable {Ω : Type v} [MeasurableSpace Ω]

theorem exists_uniform_template_anchor
    (T : ι → KGraph 3 (Fin m)) (hm : 3 ≤ m)
    (α : ℝ) (hT : ∀ i, lagrangian (T i).toPalette = α)
    (hunique : ∀ i (x : Fin m → ℝ), IsProbabilityWeight x →
      weightedValue (T i).toPalette x = lagrangian (T i).toPalette →
        x = fun _ => 1 / (m : ℝ))
    (W : Hypergraphon 3 Ω) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hF : ∀ i, W.homDensity μ (MultiColorability.family T i) = 0)
    (hext : W.edgeDensity μ = OrdinaryDensity.density (MultiColorability.family T)) :
    ∃ (i : ι) (A : Fin m → Set Ω),
      (∀ j, MeasurableSet (A j) ∧ 0 < μ (A j) ∧ μ.real (A j) = 1 / (m : ℝ)) ∧
      Pairwise (fun i j => Disjoint (A i) (A j)) ∧
      (∀ᵐ x ∂μ, ∀ᵐ y ∂μ,
        W.pairKernel μ x y = 0 ↔ ∃ j, x ∈ A j ∧ y ∈ A j) ∧
      μ (zeroClassResidual A) = 0 ∧
      (∀ᵐ p : (Ω × Ω) × I ∂(μ.prod μ).prod (volume : Measure I),
        W.conditionalPairDensity μ p.1.1 p.1.2 p.2 = W.pairKernel μ p.1.1 p.1.2) ∧
      0 < ∫ x, W.homIntegrand (T i) x ∂coordinateMeasureWith (fun j => μ[|A j]) := by
  obtain ⟨J, hfin, B, hcard, hB, hdisj, hzero, hR, hstation⟩ :=
    W.exists_finite_zeroClasses_of_multiColorability T hm μ hF hext
  let : Fintype J := hfin
  let : DecidableEq J := Classical.decEq _
  let ν : J → Measure Ω := fun j => μ[|B j]
  let : ∀ j, IsProbabilityMeasure (ν j) :=
    fun j => cond_isProbabilityMeasure (ne_of_gt (hB j).2)
  have hscore := W.ae_weightedValue_finite_zeroClasses_eq_extremal T (by omega) μ hF
    hext B (fun j => (hB j).1) (fun j => (hB j).2) hdisj hR hzero
  have hfree := W.ae_sampleGraph_homFreeFamily_with (MultiColorability.family T) μ hF ν
    (fun _ => cond_absolutelyContinuous)
  have hpositive := W.ae_sampleGraph_homIntegrand_integral_pos ν
  obtain ⟨x, hfree, hscore, hpositive⟩ := (hfree.and (hscore.and hpositive)).exists
  let Q := W.sampleGraph x
  have hsmall : Fintype.card J ≤ MultiColorability.bound m := hcard.trans (by
    unfold MultiColorability.bound BoundedColorability.bound
    omega)
  obtain ⟨i, ⟨f⟩⟩ := MultiColorability.exists_hom_of_small T Q hsmall hfree
  have hopt : weightedValue Q.toPalette (fun j => μ.real (B j)) =
      lagrangian (T i).toPalette := by
    exact hscore.trans (hext.trans ((MultiColorability.density_family T (by omega) α hT).trans
      (hT i).symm))
  obtain ⟨e, _, hw, hQ⟩ := optimal_coloring_rigidity (by omega : 0 < m) Q (T i) f
    (fun j => μ.real (B j)) (finite_zeroClassWeight_probability μ B (fun j => (hB j).1)
      hdisj hR) hcard hopt (hunique i)
  let A : Fin m → Set Ω := fun j => B (e.symm j)
  have he (a b : Ω) : (∃ j, a ∈ B j ∧ b ∈ B j) ↔ ∃ j, a ∈ A j ∧ b ∈ A j := by
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨e j, by simpa only [A, Equiv.symm_apply_apply] using hj⟩
    · rintro ⟨j, hj⟩
      exact ⟨e.symm j, hj⟩
  have hU : (⋃ j, A j) = ⋃ j, B j := by
    ext z
    constructor
    · intro hz
      obtain ⟨j, hj⟩ := mem_iUnion.mp hz
      exact mem_iUnion.mpr ⟨e.symm j, hj⟩
    · intro hz
      obtain ⟨j, hj⟩ := mem_iUnion.mp hz
      exact mem_iUnion.mpr ⟨e j, by simpa only [A, Equiv.symm_apply_apply] using hj⟩
  have hanchor : 0 < ∫ y, W.homIntegrand (T i) y
      ∂coordinateMeasureWith (fun j => μ[|A j]) := by
    have hle : (∫ y, W.homIntegrand Q y ∂coordinateMeasureWith ν) ≤
        ∫ y, W.homIntegrand (Q.relabel e) (restrict e.symm.toEmbedding y)
          ∂coordinateMeasureWith ν := by
      apply integral_mono
        (integrable_of_range_unit (W.measurable_homIntegrand Q)
          (fun y => ⟨W.homIntegrand_nonneg Q y, W.homIntegrand_le_one Q y⟩))
        (integrable_of_range_unit ((W.measurable_homIntegrand (Q.relabel e)).comp
          (measurable_restrict e.symm.toEmbedding))
          (fun y => ⟨W.homIntegrand_nonneg _ _, W.homIntegrand_le_one _ _⟩))
      exact W.homIntegrand_mono_embedding (Q.relabelInverseEmbedding e)
    rw [integral_restrict_with ν e.symm.toEmbedding (W.measurable_homIntegrand _), hQ] at hle
    exact hpositive.trans_le hle
  refine ⟨i, A, ?_, ?_, ?_, ?_, hstation, hanchor⟩
  · exact fun j => ⟨(hB (e.symm j)).1, (hB (e.symm j)).2, congrFun hw (e.symm j)⟩
  · exact fun i j hij => hdisj (fun h => hij (e.symm.injective h))
  · filter_upwards [hzero] with a ha
    filter_upwards [ha] with b hb
    exact hb.trans (he a b)
  · simpa only [zeroClassResidual, hU] using hR

end SingletonTransfer.Structure.Hypergraphon
