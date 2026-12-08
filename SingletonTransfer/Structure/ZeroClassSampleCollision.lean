module

public import SingletonTransfer.Structure.ZeroClassSampling
public import SingletonTransfer.Structure.SamplingWeightedExpectation

/-! # Repeating a zero-class label contributes exactly zero to the mixture integral -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.Hypergraphon

open MeasureTheory ProbabilityTheory Sampling Set Function
open scoped unitInterval

universe u v
variable {n : ℕ} {Ω : Type u} [MeasurableSpace Ω]
variable {J : Type v} [Countable J]

attribute [local instance] Classical.propDecidable

/-- The nonnegative edge kernel vanishes when its first two vertices belong to one zero class. -/
theorem ae_value_zero_of_firstPair_same_class (W : Hypergraphon (n+3) Ω)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : J → Set Ω)
    (hA : ∀ i, MeasurableSet (A i))
    (hzero : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ,
      W.pairKernel μ x y = 0 ↔ ∃ i, x ∈ A i ∧ y ∈ A i) (i : J) :
    ∀ᵐ x : Coordinates (n+3) (Fin (n+3)) Ω ∂coordinateMeasure μ,
      x.1 0 ∈ A i → x.1 1 ∈ A i → W.value x = 0 := by
  have hpair : ∀ᵐ p : Ω × Ω ∂μ.prod μ,
      ∀ᵐ z : PairCompletion (n+1) Ω ∂pairCompletionMeasure μ,
        p.1 ∈ A i → p.2 ∈ A i → W.value (pairCoordinates p.1 p.2 z) = 0 := by
    filter_upwards [W.zero_class_relation_ae_prod μ A hA hzero] with p hp
    by_cases hi : p.1 ∈ A i ∧ p.2 ∈ A i
    · have hK : W.pairKernel μ p.1 p.2 = 0 := hp.mpr ⟨i, hi⟩
      have hz := (integral_eq_zero_iff_of_nonneg
        (fun z => W.nonneg (pairCoordinates p.1 p.2 z))
        (W.integrable_pairCompletion μ p.1 p.2)).mp hK
      exact hz.mono (fun _ h _ _ => h)
    · exact Filter.Eventually.of_forall (fun _ hx hy => (hi ⟨hx, hy⟩).elim)
  have hall : ∀ᵐ p : (Ω × Ω) × PairCompletion (n+1) Ω
      ∂(μ.prod μ).prod (pairCompletionMeasure μ),
      p.1.1 ∈ A i → p.1.2 ∈ A i → W.value (pairCoordinates p.1.1 p.1.2 p.2) = 0 := by
    apply (Measure.ae_prod_iff_ae_ae ?_).mpr hpair
    exact ((hA i).preimage (measurable_fst.comp measurable_fst)).imp
      (((hA i).preimage (measurable_snd.comp measurable_fst)).imp
        (measurableSet_eq_fun (W.measurable_value.comp measurable_pairCoordinates) measurable_const))
  have h := (measurePreserving_pairSplitEquiv (n := n+1) μ).quasiMeasurePreserving.ae hall
  filter_upwards [h] with x hx
  have hc : pairCoordinates (pairSplitEquiv x).1.1 (pairSplitEquiv x).1.2 (pairSplitEquiv x).2 = x := by
    rw [← pairSplitEquiv_symm_apply, MeasurableEquiv.symm_apply_apply]
  rw [hc] at hx
  exact hx

/-- Symmetry gives the same zero conclusion at any two distinct edge positions. -/
theorem ae_value_zero_of_pair_same_class (W : Hypergraphon (n+3) Ω)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : J → Set Ω)
    (hA : ∀ i, MeasurableSet (A i))
    (hzero : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ,
      W.pairKernel μ x y = 0 ↔ ∃ i, x ∈ A i ∧ y ∈ A i)
    (i : J) (a b : Fin (n+3)) (hab : a ≠ b) :
    ∀ᵐ x : Coordinates (n+3) (Fin (n+3)) Ω ∂coordinateMeasure μ,
      x.1 a ∈ A i → x.1 b ∈ A i → W.value x = 0 := by
  obtain ⟨perm, hp⟩ := Equiv.Perm.exists_map_finset_eq
    ({0, 1} : Finset (Fin (n+3))) ({a, b} : Finset (Fin (n+3)))
    (by simp [hab])
  have h0 : perm 0 = a ∨ perm 0 = b := by
    have hh : perm 0 ∈ ({0, 1} : Finset (Fin (n+3))).map perm.toEmbedding :=
      Finset.mem_map.mpr ⟨0, by simp, rfl⟩
    simpa only [hp, Finset.mem_insert, Finset.mem_singleton] using hh
  have h1 : perm 1 = a ∨ perm 1 = b := by
    have hh : perm 1 ∈ ({0, 1} : Finset (Fin (n+3))).map perm.toEmbedding :=
      Finset.mem_map.mpr ⟨1, by simp, rfl⟩
    simpa only [hp, Finset.mem_insert, Finset.mem_singleton] using hh
  have h := (measurePreserving_coordinatesEquiv perm μ).quasiMeasurePreserving.ae
    (W.ae_value_zero_of_firstPair_same_class μ A hA hzero i)
  filter_upwards [h] with x hx
  intro ha hb
  rw [coordinatesEquiv_apply] at hx
  change x.1 (perm 0) ∈ A i → x.1 (perm 1) ∈ A i →
    W.value (restrict perm.toEmbedding x) = 0 at hx
  have hh : W.value (restrict perm.toEmbedding x) = 0 := hx
    (h0.elim (fun he => he.symm ▸ ha) (fun he => he.symm ▸ hb))
    (h1.elim (fun he => he.symm ▸ ha) (fun he => he.symm ▸ hb))
  simpa only [W.symmetric] using hh

/-- Independent absolutely continuous laws supported on the same class in two positions
give an almost surely zero edge value, even though their actual vertices are sampled independently. -/
theorem ae_value_zero_of_laws_in_same_class (W : Hypergraphon (n+3) Ω)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : J → Set Ω)
    (hA : ∀ i, MeasurableSet (A i))
    (hzero : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ,
      W.pairKernel μ x y = 0 ↔ ∃ i, x ∈ A i ∧ y ∈ A i)
    (ν : Fin (n+3) → Measure Ω) [∀ a, IsProbabilityMeasure (ν a)]
    (hν : ∀ a, ν a ≪ μ) (i : J) (a b : Fin (n+3)) (hab : a ≠ b)
    (ha : ∀ᵐ x ∂ν a, x ∈ A i) (hb : ∀ᵐ x ∂ν b, x ∈ A i) :
    ∀ᵐ x : Coordinates (n+3) (Fin (n+3)) Ω ∂coordinateMeasureWith ν, W.value x = 0 := by
  have h := (W.ae_value_zero_of_pair_same_class μ A hA hzero i a b hab).filter_mono
    (coordinateMeasureWith_absolutelyContinuous μ ν hν).ae_le
  have ha' := (Measure.quasiMeasurePreserving_fst (μ := Measure.pi ν)
    (ν := Measure.pi (fun _ : AuxFace (n+3) (Fin (n+3)) => (volume : Measure I)))).ae
      ((measurePreserving_eval ν a).quasiMeasurePreserving.ae ha)
  have hb' := (Measure.quasiMeasurePreserving_fst (μ := Measure.pi ν)
    (ν := Measure.pi (fun _ : AuxFace (n+3) (Fin (n+3)) => (volume : Measure I)))).ae
      ((measurePreserving_eval ν b).quasiMeasurePreserving.ae hb)
  filter_upwards [h, ha', hb'] with x hx ha hb
  exact hx ha hb

/-- The actual mixture edge integral is zero for every label tuple repeating a class representative. -/
theorem averagedEdgeValue_zero_of_repeated_class (W : Hypergraphon (n+3) Ω)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : J → Set Ω)
    (hA : ∀ i, MeasurableSet (A i))
    (hzero : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ,
      W.pairKernel μ x y = 0 ↔ ∃ i, x ∈ A i ∧ y ∈ A i)
    (S : Finset J) (N : ℕ)
    [∀ v, IsProbabilityMeasure (zeroClassSampleLaw μ A S N v)]
    (f : Fin (n+3) → S ⊕ Fin N) (i : S) (a b : Fin (n+3)) (hab : a ≠ b)
    (ha : f a = Sum.inl i) (hb : f b = Sum.inl i) :
    W.averagedEdgeValue (zeroClassSampleLaw μ A S N) f = 0 := by
  apply integral_eq_zero_of_ae
  apply W.ae_value_zero_of_laws_in_same_class μ A hA hzero
    (fun l => zeroClassSampleLaw μ A S N (f l))
    (fun l => zeroClassSampleLaw_absolutelyContinuous μ A S N (f l)) i.val a b hab
  · simpa only [ha, zeroClassSampleLaw, Sum.elim_inl] using ae_cond_mem (μ := μ) (hA i.val)
  · simpa only [hb, zeroClassSampleLaw, Sum.elim_inl] using ae_cond_mem (μ := μ) (hA i.val)

end SingletonTransfer.Structure.Hypergraphon
