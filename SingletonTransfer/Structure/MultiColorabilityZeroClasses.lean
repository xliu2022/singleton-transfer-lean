module

public import SingletonTransfer.Structure.MultiColorabilitySampling
public import SingletonTransfer.Structure.ZeroKernelExtremal

/-!
# Actual extremal kernels have at most the template number of zero classes

The residual part is null: otherwise arbitrarily many residual samples have
positive pair completion probabilities.  The same finite obstruction bounds
the number of positive zero classes.  Stationarity and the zero classes are
obtained from extremality, not supplied as additional structural assumptions.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Structure.Hypergraphon

open MeasureTheory ProbabilityTheory Sampling Set
open scoped unitInterval

attribute [local instance] Classical.propDecidable

universe u v w
variable {ι : Type u} {m : ℕ} {Ω : Type v} [MeasurableSpace Ω]
variable {J : Type w} [Countable J]

theorem zeroClassSample_card_le_template
    (T : ι → KGraph 3 (Fin m)) (W : Hypergraphon 3 Ω)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hF : ∀ i, W.homDensity μ (MultiColorability.family T i) = 0)
    (A : J → Set Ω) (hA : ∀ i, MeasurableSet (A i))
    (hdisj : Pairwise (fun i j => Disjoint (A i) (A j)))
    (hzero : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ,
      W.pairKernel μ x y = 0 ↔ ∃ i, x ∈ A i ∧ y ∈ A i)
    (hstation : ∀ᵐ p : (Ω × Ω) × I ∂(μ.prod μ).prod (volume : Measure I),
      W.conditionalPairDensity μ p.1.1 p.1.2 p.2 = W.pairKernel μ p.1.1 p.1.2)
    (S : Finset J) (N : ℕ)
    [∀ v, IsProbabilityMeasure (zeroClassSampleLaw μ A S N v)]
    (hn : S.card + N ≤ m+1) : S.card + N ≤ m := by
  let ν := zeroClassSampleLaw μ A S N
  have hp := W.ae_zeroClassSample_pair_positive μ A hA hdisj hzero hstation S N
  have hc := W.card_le_of_positive_pairs T μ hF ν
    (zeroClassSampleLaw_absolutelyContinuous μ A S N)
    (by simpa only [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin] using hn)
    (W.ae_pair_positive_of_full_sample μ ν hp)
  simpa only [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin] using hc

theorem zeroClass_residual_null_and_finite
    (T : ι → KGraph 3 (Fin m)) (W : Hypergraphon 3 Ω)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hF : ∀ i, W.homDensity μ (MultiColorability.family T i) = 0)
    (A : J → Set Ω) (hA : ∀ i, MeasurableSet (A i)) (hpos : ∀ i, 0 < μ (A i))
    (hdisj : Pairwise (fun i j => Disjoint (A i) (A j)))
    (hzero : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ,
      W.pairKernel μ x y = 0 ↔ ∃ i, x ∈ A i ∧ y ∈ A i)
    (hstation : ∀ᵐ p : (Ω × Ω) × I ∂(μ.prod μ).prod (volume : Measure I),
      W.conditionalPairDensity μ p.1.1 p.1.2 p.2 = W.pairKernel μ p.1.1 p.1.2) :
    μ (zeroClassResidual A) = 0 ∧ Finite J ∧ ∀ S : Finset J, S.card ≤ m := by
  have hR : μ (zeroClassResidual A) = 0 := by
    by_contra hR
    let : ∀ v, IsProbabilityMeasure (zeroClassSampleLaw μ A ∅ (m+1) v) :=
      zeroClassSampleLaw_probability μ A ∅ (m+1) hpos (fun _ => pos_iff_ne_zero.mpr hR)
    have hc := W.zeroClassSample_card_le_template T μ hF A hA hdisj hzero hstation
      ∅ (m+1) (by simp)
    simp only [Finset.card_empty, zero_add] at hc
    omega
  have hbound (S : Finset J) : S.card ≤ m := by
    by_contra hn
    obtain ⟨U, _, hU⟩ := Finset.exists_subset_card_eq (show m+1 ≤ S.card by omega)
    let : ∀ v, IsProbabilityMeasure (zeroClassSampleLaw μ A U 0 v) :=
      zeroClassSampleLaw_probability μ A U 0 hpos (fun h => (h rfl).elim)
    have hc := W.zeroClassSample_card_le_template T μ hF A hA hdisj hzero hstation
      U 0 (by omega)
    omega
  have hfinite : (Set.univ : Set J).Finite := by
    by_contra hinf
    obtain ⟨S, _, hS⟩ := Set.Infinite.exists_subset_card_eq hinf (m+1)
    have := hbound S
    omega
  exact ⟨hR, Finite.of_finite_univ hfinite, hbound⟩

/-- Every actual extremal kernel for this finite forbidden family has a
finite positive zero-class partition covering the entire probability space. -/
theorem exists_finite_zeroClasses_of_multiColorability [Nonempty ι]
    (T : ι → KGraph 3 (Fin m)) (hm : 3 ≤ m)
    (W : Hypergraphon 3 Ω) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hF : ∀ i, W.homDensity μ (MultiColorability.family T i) = 0)
    (hext : W.edgeDensity μ = OrdinaryDensity.density (MultiColorability.family T)) :
    ∃ (J : Type v) (_ : Fintype J) (A : J → Set Ω),
      Fintype.card J ≤ m ∧
      (∀ i, MeasurableSet (A i) ∧ 0 < μ (A i)) ∧
      Pairwise (fun i j => Disjoint (A i) (A j)) ∧
      (∀ᵐ x ∂μ, ∀ᵐ y ∂μ,
        W.pairKernel μ x y = 0 ↔ ∃ i, x ∈ A i ∧ y ∈ A i) ∧
      μ (zeroClassResidual A) = 0 ∧
      (∀ᵐ p : (Ω × Ω) × I ∂(μ.prod μ).prod (volume : Measure I),
        W.conditionalPairDensity μ p.1.1 p.1.2 p.2 = W.pairKernel μ p.1.1 p.1.2) := by
  let _ : Nonempty (MultiColorability.Index T) := MultiColorability.nonemptyIndex T hm
  let i₀ : MultiColorability.Index T := Classical.arbitrary _
  have hedge := MultiColorability.family_edges_nonempty T (show 0 < m by omega)
  have hstation := W.conditionalPairDensity_eq_pairKernel_ae_of_extremal
    (MultiColorability.tests T) μ hedge hF hext
  obtain ⟨J, hcount, A, hA, hdisj, hzero, _⟩ :=
    W.zero_class_decomposition_of_extremal (MultiColorability.tests T) i₀ μ hedge hF hext
  let : Countable J := hcount
  obtain ⟨hR, hfin, hbound⟩ := W.zeroClass_residual_null_and_finite T μ hF A
    (fun i => (hA i).1) (fun i => (hA i).2) hdisj hzero hstation
  let : Finite J := hfin
  let : Fintype J := Fintype.ofFinite J
  exact ⟨J, inferInstance, A, by simpa using hbound Finset.univ,
    hA, hdisj, hzero, hR, hstation⟩

end SingletonTransfer.Structure.Hypergraphon
