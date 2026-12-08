module

public import SingletonTransfer.Structure.MultiColorabilityZeroClasses
public import SingletonTransfer.Structure.SamplingResidualError
public import SingletonTransfer.Structure.ZeroClassSampleCollision
public import SingletonTransfer.Structure.SamplingHomFreeWith

/-!
# Exact first moments for a finite partition by positive zero classes

There is no residual collision error when the finite zero classes cover
the probability space.  The actual transversal score then equals the
extremal density almost surely.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Structure.Hypergraphon

open MeasureTheory ProbabilityTheory Sampling Palette Set
open scoped BigOperators unitInterval

attribute [local instance] Classical.propDecidable

universe u v w
variable {Ω : Type u} [MeasurableSpace Ω] {J : Type v} [Fintype J] [DecidableEq J]

omit [Fintype J] [DecidableEq J] in
theorem ae_mem_zeroClass_union (μ : Measure Ω) (A : J → Set Ω)
    (hR : μ (zeroClassResidual A) = 0) : ∀ᵐ x ∂μ, x ∈ ⋃ i, A i := by
  exact hR

omit [DecidableEq J] in
theorem mixtureMeasure_finite_zeroClasses (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : J → Set Ω) (hA : ∀ i, MeasurableSet (A i))
    (hdisj : Pairwise (fun i j => Disjoint (A i) (A j)))
    (hR : μ (zeroClassResidual A) = 0) :
    mixtureMeasure (fun i => μ.real (A i)) (fun i => μ[|A i]) = μ := by
  have hs (i : J) : ENNReal.ofReal (μ.real (A i)) • μ[|A i] = μ.restrict (A i) := by
    rw [ofReal_measureReal]
    ext E hE
    rw [Measure.smul_apply, smul_eq_mul, mul_comm, cond_mul_eq_inter (hA i) E μ,
      Measure.restrict_apply hE, inter_comm]
  unfold mixtureMeasure
  simp_rw [hs]
  rw [← Measure.sum_fintype, ← Measure.restrict_iUnion hdisj hA]
  exact Measure.restrict_eq_self_of_ae_mem (ae_mem_zeroClass_union μ A hR)

omit [DecidableEq J] in
theorem finite_zeroClassWeight_probability (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : J → Set Ω) (hA : ∀ i, MeasurableSet (A i))
    (hdisj : Pairwise (fun i j => Disjoint (A i) (A j)))
    (hR : μ (zeroClassResidual A) = 0) :
    IsProbabilityWeight (fun i => μ.real (A i)) := by
  refine ⟨fun i => measureReal_nonneg, ?_⟩
  change (∑ i, μ.real (A i)) = 1
  rw [← measureReal_iUnion_fintype (μ := μ) hdisj hA]
  have hfull := (ae_mem_iff_measure_eq (MeasurableSet.iUnion hA).nullMeasurableSet).mp
    (ae_mem_zeroClass_union μ A hR)
  simp only [measureReal_def, hfull, measure_univ, ENNReal.toReal_one]

omit [Fintype J] [DecidableEq J] in
theorem finite_zeroClassWeight_positive (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : J → Set Ω) (hpos : ∀ i, 0 < μ (A i)) (i : J) : 0 < μ.real (A i) :=
  ENNReal.toReal_pos (ne_of_gt (hpos i)) (measure_ne_top μ (A i))

theorem integral_weightedValue_finite_zeroClasses (W : Hypergraphon 3 Ω)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : J → Set Ω) (hA : ∀ i, MeasurableSet (A i)) (hpos : ∀ i, 0 < μ (A i))
    (hdisj : Pairwise (fun i j => Disjoint (A i) (A j)))
    (hR : μ (zeroClassResidual A) = 0)
    (hzero : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ,
      W.pairKernel μ x y = 0 ↔ ∃ i, x ∈ A i ∧ y ∈ A i) :
    (∫ x, weightedValue (W.sampleGraph x).toPalette (fun i => μ.real (A i))
      ∂sampleMeasureWith (fun i => μ[|A i])) = W.edgeDensity μ := by
  let ν : J → Measure Ω := fun i => μ[|A i]
  let : ∀ i, IsProbabilityMeasure (ν i) :=
    fun i => cond_isProbabilityMeasure (ne_of_gt (hpos i))
  have hcoll (f : Fin 3 → J) (a b : Fin 3) (hab : a ≠ b) (hf : f a = f b)
      (_ : f a ∉ (∅ : Set J)) : W.averagedEdgeValue ν f = 0 := by
    apply integral_eq_zero_of_ae
    apply W.ae_value_zero_of_laws_in_same_class μ A hA hzero (fun l => ν (f l))
      (fun _ => cond_absolutelyContinuous) (f a) a b hab
    · exact ae_cond_mem (μ := μ) (hA (f a))
    · simpa only [hf] using ae_cond_mem (μ := μ) (hA (f b))
  have h := W.mixture_sub_integral_weightedValue_le (fun i => μ.real (A i))
    (finite_zeroClassWeight_probability μ A hA hdisj hR) ν ∅ hcoll
    (show (0 : ℝ) ≤ 0 by rfl) (fun _ h => h.elim)
  rw [mixtureMeasure_finite_zeroClasses μ A hA hdisj hR] at h
  linarith

theorem ae_weightedValue_finite_zeroClasses_eq_extremal
    {ι : Type w} {m : ℕ} [Nonempty ι]
    (T : ι → KGraph 3 (Fin m)) (hm : 0 < m) (W : Hypergraphon 3 Ω)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hF : ∀ i, W.homDensity μ (MultiColorability.family T i) = 0)
    (hext : W.edgeDensity μ = OrdinaryDensity.density (MultiColorability.family T))
    (A : J → Set Ω) (hA : ∀ i, MeasurableSet (A i)) (hpos : ∀ i, 0 < μ (A i))
    (hdisj : Pairwise (fun i j => Disjoint (A i) (A j)))
    (hR : μ (zeroClassResidual A) = 0)
    (hzero : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ,
      W.pairKernel μ x y = 0 ↔ ∃ i, x ∈ A i ∧ y ∈ A i) :
    ∀ᵐ x ∂sampleMeasureWith (fun i => μ[|A i]),
      weightedValue (W.sampleGraph x).toPalette (fun i => μ.real (A i)) = W.edgeDensity μ := by
  let ν : J → Measure Ω := fun i => μ[|A i]
  let : ∀ i, IsProbabilityMeasure (ν i) :=
    fun i => cond_isProbabilityMeasure (ne_of_gt (hpos i))
  have hle := W.ae_weightedValue_sample_le_density (MultiColorability.family T)
    (MultiColorability.family_edges_nonempty T hm) μ hF ν
    (fun _ => cond_absolutelyContinuous) (fun i => μ.real (A i))
    (finite_zeroClassWeight_probability μ A hA hdisj hR)
  rw [← hext] at hle
  have hmean := W.integral_weightedValue_finite_zeroClasses μ A hA hpos hdisj hR hzero
  have hi := W.integrable_weightedValue_sample_with (fun i => μ.real (A i)) ν
  have hz : (fun x => W.edgeDensity μ -
      weightedValue (W.sampleGraph x).toPalette (fun i => μ.real (A i))) =ᵐ[
        sampleMeasureWith ν] 0 := by
    apply (integral_eq_zero_iff_of_nonneg_ae (hle.mono (fun _ h => sub_nonneg.mpr h))
      ((integrable_const _).sub hi)).mp
    rw [integral_sub (integrable_const _) hi, hmean]
    simp
  filter_upwards [hz] with x hx
  exact (sub_eq_zero.mp hx).symm

end SingletonTransfer.Structure.Hypergraphon
