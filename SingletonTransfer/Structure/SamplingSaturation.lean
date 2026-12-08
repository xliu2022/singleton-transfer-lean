module

public import SingletonTransfer.Structure.SamplingClassCap
public import SingletonTransfer.Structure.SamplingCoordinateMixture

/-! # Almost-everywhere saturation of the original kernel on mixed zero classes -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.Hypergraphon

open MeasureTheory ProbabilityTheory Sampling Set Palette
open scoped unitInterval

universe u
variable {n q : ℕ} {Ω : Type u} [MeasurableSpace Ω]

attribute [local instance] Classical.propDecidable

def HasZeroClass (A : Fin q → Set Ω) (x : Fin (n+3) → Ω) : Prop :=
  ∃ a i, x a ∈ A i

def DistinctZeroClasses (A : Fin q → Set Ω) (x : Fin (n+3) → Ω) : Prop :=
  ∀ a b i, x a ∈ A i → x b ∈ A i → a = b

/-- A unit-bounded actual edge kernel with conditional mean one is one
almost surely under that conditional law. -/
theorem ae_value_eq_one_of_averagedEdgeValue_eq_one
    (W : Hypergraphon (n+3) Ω) (ν : JoinLabel q → Measure Ω)
    [∀ l, IsProbabilityMeasure (ν l)] (f : Fin (n+3) → JoinLabel q)
    (hmean : W.averagedEdgeValue ν f = 1) :
    ∀ᵐ x ∂coordinateMeasureWith (fun a => ν (f a)), W.value x = 1 := by
  have hi : Integrable W.value (coordinateMeasureWith (fun a => ν (f a))) :=
    integrable_of_range_unit W.measurable_value (fun x => ⟨W.nonneg x, W.le_one x⟩)
  have he : (∫ x, 1-W.value x ∂coordinateMeasureWith (fun a => ν (f a))) = 0 := by
    rw [integral_sub (integrable_const (1 : ℝ)) hi]
    simp only [integral_const, probReal_univ, one_smul]
    change 1-W.averagedEdgeValue ν f = 0
    rw [hmean, sub_self]
  have hz := (integral_eq_zero_iff_of_nonneg (fun x => sub_nonneg.mpr (W.le_one x))
    ((integrable_const (1 : ℝ)).sub hi)).mp he
  exact hz.mono (fun _ h => (sub_eq_zero.mp h).symm)

/-- Equality of all mixed conditional means forces saturation on the
original coordinate space, rather than on a postulated finite model. -/
theorem ae_value_eq_one_on_mixed_zeroClasses
    (W : Hypergraphon (n+3) Ω) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Fin q → Set Ω) (hA : ∀ i, MeasurableSet (A i))
    (hdisj : Pairwise (fun i j => Disjoint (A i) (A j)))
    [∀ l, IsProbabilityMeasure (zeroClassConditionalLaw μ A l)]
    (hmean : ∀ f : Fin (n+3) → JoinLabel q, HasRoot f → DistinctRoots f →
      W.averagedEdgeValue (zeroClassConditionalLaw μ A) f = 1) :
    ∀ᵐ x : Coordinates (n+3) (Fin (n+3)) Ω ∂coordinateMeasure μ,
      HasZeroClass A x.1 → DistinctZeroClasses A x.1 → W.value x = 1 := by
  have hmix := mixtureMeasure_zeroClassCells μ A hA hdisj
  rw [← hmix]
  apply ae_coordinateMeasure_mixtureMeasure
  intro f
  by_cases hf : HasRoot f ∧ DistinctRoots f
  · exact (W.ae_value_eq_one_of_averagedEdgeValue_eq_one
      (zeroClassConditionalLaw μ A) f (hmean f hf.1 hf.2)).mono (fun _ h _ _ => h)
  · filter_upwards [ae_coordinate_mem_zeroClassCells μ A hA f] with x hx
    intro hhas hdistinct
    apply False.elim (hf ?_)
    constructor
    · obtain ⟨a, i, hi⟩ := hhas
      exact ⟨a, i, (mem_class_iff_cell_label A hdisj (f a) (x.1 a) (hx a) i).mp hi⟩
    · intro a b i ha hb
      exact hdistinct a b i
        ((mem_class_iff_cell_label A hdisj (f a) (x.1 a) (hx a) i).mpr ha)
        ((mem_class_iff_cell_label A hdisj (f b) (x.1 b) (hx b) i).mpr hb)

/-- The previously proved pair-zero relation gives the full repeated-class
vanishing rule on the actual edge coordinate space. -/
theorem ae_value_eq_zero_of_repeated_zeroClass
    (W : Hypergraphon (n+3) Ω) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Fin q → Set Ω) (hA : ∀ i, MeasurableSet (A i))
    (hzero : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ,
      W.pairKernel μ x y = 0 ↔ ∃ i, x ∈ A i ∧ y ∈ A i) :
    ∀ᵐ x : Coordinates (n+3) (Fin (n+3)) Ω ∂coordinateMeasure μ,
      ¬DistinctZeroClasses A x.1 → W.value x = 0 := by
  have hpair (a b : Fin (n+3)) (i : Fin q) :
      ∀ᵐ x : Coordinates (n+3) (Fin (n+3)) Ω ∂coordinateMeasure μ,
        a ≠ b → x.1 a ∈ A i → x.1 b ∈ A i → W.value x = 0 := by
    by_cases hab : a = b
    · exact Filter.Eventually.of_forall (fun _ h => (h hab).elim)
    · exact (W.ae_value_zero_of_pair_same_class μ A hA hzero i a b hab).mono
        (fun _ h _ => h)
  filter_upwards [ae_all_iff.mpr (fun a => ae_all_iff.mpr (fun b => ae_all_iff.mpr (hpair a b)))]
    with x hx
  intro hnot
  simp only [DistinctZeroClasses, not_forall] at hnot
  obtain ⟨a, b, i, ha, hb, hab⟩ := hnot
  exact hx a b i hab ha hb

end SingletonTransfer.Structure.Hypergraphon
