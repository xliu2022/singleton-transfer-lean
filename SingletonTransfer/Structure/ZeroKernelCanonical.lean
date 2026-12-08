module

public import SingletonTransfer.Structure.ZeroKernelDecomposition
public import Mathlib.Probability.ConditionalProbability

/-! # Canonicality of the positive zero classes -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.ZeroKernel

open MeasureTheory ProbabilityTheory Set

universe u v
variable {X : Type u} [MeasurableSpace X] {J : Type v}

/-- Any positive measurable zero square with the common class mass agrees
almost everywhere with one of the actual zero classes. -/
theorem positive_zero_square_eq_class
    (μ : Measure X) [IsProbabilityMeasure μ] (K : X → X → ℝ)
    (A : J → Set X) (hdisj : Pairwise (fun i j => Disjoint (A i) (A j)))
    (hrel : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, K x y = 0 ↔ ∃ i, x ∈ A i ∧ y ∈ A i)
    {w : ℝ} (hmass : ∀ i, μ.real (A i) = w)
    (B : Set X) (hB : MeasurableSet B) (hBpos : μ B ≠ 0) (hBmass : μ.real B = w)
    (hzero : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, x ∈ B → y ∈ B → K x y = 0) :
    ∃ i, B =ᵐ[μ] A i := by
  let ν := μ[|B]
  let : IsProbabilityMeasure ν := cond_isProbabilityMeasure hBpos
  have hac : ν ≪ μ := cond_absolutelyContinuous
  have hr : ∀ᵐ x ∂ν, ∀ᵐ y ∂ν, K x y = 0 ↔ ∃ i, x ∈ A i ∧ y ∈ A i :=
    (hrel.mono (fun _ h => h.filter_mono hac.ae_le)).filter_mono hac.ae_le
  have hz : ∀ᵐ x ∂ν, ∀ᵐ y ∂ν, x ∈ B → y ∈ B → K x y = 0 :=
    (hzero.mono (fun _ h => h.filter_mono hac.ae_le)).filter_mono hac.ae_le
  have hmem : ∀ᵐ x ∂ν, x ∈ B := ae_cond_mem hB
  obtain ⟨x, hxB, hxr, hxz⟩ := (hmem.and (hr.and hz)).exists
  obtain ⟨y, hyB, hyr, hyz⟩ := (hmem.and (hxr.and hxz)).exists
  obtain ⟨i, hxi, _⟩ := hyr.mp (hyz hxB hyB)
  have hi : ∀ᵐ y ∂ν, y ∈ A i := by
    filter_upwards [hmem, hxr, hxz] with y hyB hyr hyz
    obtain ⟨j, hxj, hyj⟩ := hyr.mp (hyz hxB hyB)
    have hji : j = i := by
      by_contra h
      exact disjoint_left.mp (hdisj h) hxj hxi
    simpa only [hji] using hyj
  have hirestrict : ∀ᵐ y ∂μ.restrict B, y ∈ A i := by
    exact (Measure.ae_ennreal_smul_measure_iff
      (by simp only [ne_eq, ENNReal.inv_eq_zero, measure_ne_top, not_false_eq_true])).mp hi
  have hsubset : B ≤ᵐ[μ] A i := (ae_restrict_iff' hB).mp hirestrict
  have hmeasure : μ (A i) = μ B := by
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ (A i)) (measure_ne_top μ B)).mp
    exact (hmass i).trans hBmass.symm
  exact ⟨i, ae_eq_of_ae_subset_of_measure_ge hsubset hmeasure.le hB.nullMeasurableSet
    (measure_ne_top μ (A i))⟩

end SingletonTransfer.Structure.ZeroKernel
