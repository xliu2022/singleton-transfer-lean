module

public import SingletonTransfer.Structure.StationarityTheorem
public import SingletonTransfer.Structure.SamplingAmbient
public import Mathlib.Probability.ConditionalProbability

/-! # Actual conditional laws for one representative from each zero class -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.Hypergraphon

open MeasureTheory ProbabilityTheory Sampling Set
open scoped unitInterval

universe u v w
variable {n : ℕ} {Ω : Type u} [MeasurableSpace Ω]
variable {J : Type v} [Countable J]
variable {V : Type w} [Fintype V] [DecidableEq V]

attribute [local instance] Classical.propDecidable

/-- The complement of all positive zero classes. -/
def zeroClassResidual (A : J → Set Ω) : Set Ω := (⋃ i, A i)ᶜ

theorem measurableSet_zeroClassResidual (A : J → Set Ω) (hA : ∀ i, MeasurableSet (A i)) :
    MeasurableSet (zeroClassResidual A) := (MeasurableSet.iUnion hA).compl

/-- Genuine independent laws for a finite set of class representatives and residual labels. -/
def zeroClassSampleLaw (μ : Measure Ω) (A : J → Set Ω) (S : Finset J) (N : ℕ) :
    S ⊕ Fin N → Measure Ω :=
  Sum.elim (fun i => μ[|A i.val]) (fun _ => μ[|zeroClassResidual A])

omit [Countable J] in
theorem zeroClassSampleLaw_probability (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : J → Set Ω) (S : Finset J) (N : ℕ)
    (hA : ∀ i, 0 < μ (A i)) (hR : N ≠ 0 → 0 < μ (zeroClassResidual A)) :
    ∀ v, IsProbabilityMeasure (zeroClassSampleLaw μ A S N v) := by
  intro v
  cases v with
  | inl i => exact cond_isProbabilityMeasure (ne_of_gt (hA i.val))
  | inr j => exact cond_isProbabilityMeasure (ne_of_gt (hR (by have := j.isLt; omega)))

omit [Countable J] in
theorem zeroClassSampleLaw_absolutelyContinuous (μ : Measure Ω) (A : J → Set Ω)
    (S : Finset J) (N : ℕ) (v : S ⊕ Fin N) : zeroClassSampleLaw μ A S N v ≪ μ := by
  cases v <;> exact cond_absolutelyContinuous

/-- The pair-zero description is a measurable event and hence holds for the genuine product law. -/
theorem zero_class_relation_ae_prod (W : Hypergraphon (n+3) Ω) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A : J → Set Ω) (hA : ∀ i, MeasurableSet (A i))
    (hzero : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ,
      W.pairKernel μ x y = 0 ↔ ∃ i, x ∈ A i ∧ y ∈ A i) :
    ∀ᵐ p : Ω × Ω ∂μ.prod μ,
      W.pairKernel μ p.1 p.2 = 0 ↔ ∃ i, p.1 ∈ A i ∧ p.2 ∈ A i := by
  apply (Measure.ae_prod_iff_ae_ae ?_).mpr hzero
  apply (measurableSet_eq_fun (W.measurable_pairKernel μ) measurable_const).iff
  convert MeasurableSet.iUnion (fun i =>
    (hA i).preimage measurable_fst |>.inter ((hA i).preimage measurable_snd)) using 1
  ext p
  simp

/-- Two independent absolutely continuous laws avoiding a common zero class have positive
conditional pair density, including the actual shared pair coordinate. -/
theorem ae_conditionalPairDensity_pos_of_no_common_class
    (W : Hypergraphon (n+3) Ω) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : J → Set Ω) (hA : ∀ i, MeasurableSet (A i))
    (hzero : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ,
      W.pairKernel μ x y = 0 ↔ ∃ i, x ∈ A i ∧ y ∈ A i)
    (hstation : ∀ᵐ p : (Ω × Ω) × I ∂(μ.prod μ).prod (volume : Measure I),
      W.conditionalPairDensity μ p.1.1 p.1.2 p.2 = W.pairKernel μ p.1.1 p.1.2)
    (ν ξ : Measure Ω) [IsProbabilityMeasure ν] [IsProbabilityMeasure ξ]
    (hν : ν ≪ μ) (hξ : ξ ≪ μ)
    (havoid : ∀ᵐ p : Ω × Ω ∂ν.prod ξ, ¬∃ i, p.1 ∈ A i ∧ p.2 ∈ A i) :
    ∀ᵐ p : (Ω × Ω) × I ∂(ν.prod ξ).prod (volume : Measure I),
      0 < W.conditionalPairDensity μ p.1.1 p.1.2 p.2 := by
  have hrel := (W.zero_class_relation_ae_prod μ A hA hzero).filter_mono (hν.prod hξ).ae_le
  have hpos : ∀ᵐ p : Ω × Ω ∂ν.prod ξ, 0 < W.pairKernel μ p.1 p.2 := by
    filter_upwards [hrel, havoid] with p hp hn
    exact lt_of_le_of_ne (W.pairKernel_nonneg μ p.1 p.2) (fun h => hn (hp.mp h.symm))
  have hpos' := (Measure.quasiMeasurePreserving_fst (μ := ν.prod ξ) (ν := (volume : Measure I))).ae hpos
  have hs := hstation.filter_mono ((hν.prod hξ).prod Measure.AbsolutelyContinuous.rfl).ae_le
  filter_upwards [hpos', hs] with p hp hs
  simpa only [hs] using hp

/-- Distinct labels of a transversal sample cannot lie in one common zero class. -/
theorem zeroClassSampleLaw_avoids_common_class
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : J → Set Ω)
    (hA : ∀ i, MeasurableSet (A i))
    (hdisj : Pairwise (fun i j => Disjoint (A i) (A j)))
    (S : Finset J) (N : ℕ)
    [∀ v, IsProbabilityMeasure (zeroClassSampleLaw μ A S N v)]
    (v w : S ⊕ Fin N) (hvw : v ≠ w) :
    ∀ᵐ p : Ω × Ω ∂(zeroClassSampleLaw μ A S N v).prod (zeroClassSampleLaw μ A S N w),
      ¬∃ i, p.1 ∈ A i ∧ p.2 ∈ A i := by
  have hR := measurableSet_zeroClassResidual A hA
  have hnot (x : Ω) (hx : x ∈ zeroClassResidual A) (i : J) : x ∉ A i := by
    exact fun hi => hx (mem_iUnion.mpr ⟨i, hi⟩)
  have hsame (i j : J) (x : Ω) (hi : x ∈ A i) (hj : x ∈ A j) : i = j := by
    by_contra hij
    exact Set.disjoint_left.mp (hdisj hij) hi hj
  cases v with
  | inl i =>
      have hi := (Measure.quasiMeasurePreserving_fst (μ := zeroClassSampleLaw μ A S N (Sum.inl i))
        (ν := zeroClassSampleLaw μ A S N w)).ae (ae_cond_mem (μ := μ) (hA i.val))
      cases w with
      | inl j =>
          have hj := (Measure.quasiMeasurePreserving_snd (μ := zeroClassSampleLaw μ A S N (Sum.inl i))
            (ν := zeroClassSampleLaw μ A S N (Sum.inl j))).ae (ae_cond_mem (μ := μ) (hA j.val))
          filter_upwards [hi, hj] with p hi hj
          rintro ⟨l, hl, hl'⟩
          exact hvw (congrArg Sum.inl (Subtype.ext ((hsame _ _ _ hi hl).trans (hsame _ _ _ hj hl').symm)))
      | inr j =>
          have hj := (Measure.quasiMeasurePreserving_snd (μ := zeroClassSampleLaw μ A S N (Sum.inl i))
            (ν := zeroClassSampleLaw μ A S N (Sum.inr j))).ae (ae_cond_mem (μ := μ) hR)
          filter_upwards [hj] with p hj
          rintro ⟨l, _, hl⟩
          exact hnot _ hj _ hl
  | inr i =>
      have hi := (Measure.quasiMeasurePreserving_fst (μ := zeroClassSampleLaw μ A S N (Sum.inr i))
        (ν := zeroClassSampleLaw μ A S N w)).ae (ae_cond_mem (μ := μ) hR)
      filter_upwards [hi] with p hi
      rintro ⟨l, hl, _⟩
      exact hnot _ hi _ hl

/-- The two selected vertices and their shared face have exactly the independent conditional law. -/
theorem measurePreserving_pairCoordinate_with (ν : V → Measure Ω)
    [∀ i, IsProbabilityMeasure (ν i)] (p : PairAttachment.Pair V) :
    MeasurePreserving (fun x : Coordinates (n+3) V Ω =>
      ((x.1 p.val.1, x.1 p.val.2), x.2 (PairAttachment.pairFace p)))
      (coordinateMeasureWith ν) ((ν p.val.1).prod (ν p.val.2) |>.prod (volume : Measure I)) := by
  have hind := (iIndepFun_pi (μ := ν)
    (fun i => (measurable_id : Measurable (id : Ω → Ω)).aemeasurable)).indepFun p.property
  have hmap := hind.map_prod_eq_prod_map_map
    (measurable_pi_apply p.val.1).aemeasurable (measurable_pi_apply p.val.2).aemeasurable
  rw [(measurePreserving_eval ν p.val.1).map_eq,
    (measurePreserving_eval ν p.val.2).map_eq] at hmap
  have hv : MeasurePreserving (fun x : V → Ω => (x p.val.1, x p.val.2))
      (Measure.pi ν) ((ν p.val.1).prod (ν p.val.2)) := ⟨by fun_prop, hmap⟩
  exact hv.prod (measurePreserving_eval
    (fun _ : AuxFace (n+3) V => (volume : Measure I)) (PairAttachment.pairFace p))

/-- In the real finite sample, every distinct label pair has positive conditional pair density. -/
theorem ae_zeroClassSample_pair_positive
    (W : Hypergraphon (n+3) Ω) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : J → Set Ω) (hA : ∀ i, MeasurableSet (A i))
    (hdisj : Pairwise (fun i j => Disjoint (A i) (A j)))
    (hzero : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ,
      W.pairKernel μ x y = 0 ↔ ∃ i, x ∈ A i ∧ y ∈ A i)
    (hstation : ∀ᵐ p : (Ω × Ω) × I ∂(μ.prod μ).prod (volume : Measure I),
      W.conditionalPairDensity μ p.1.1 p.1.2 p.2 = W.pairKernel μ p.1.1 p.1.2)
    (S : Finset J) (N : ℕ)
    [∀ v, IsProbabilityMeasure (zeroClassSampleLaw μ A S N v)] :
    ∀ᵐ x : SampleSpace (n+3) (S ⊕ Fin N) Ω ∂sampleMeasureWith (zeroClassSampleLaw μ A S N),
      ∀ p : PairAttachment.Pair (S ⊕ Fin N),
        0 < W.conditionalPairDensity μ (x.1.1 p.val.1) (x.1.1 p.val.2)
          (x.1.2 (PairAttachment.pairFace p)) := by
  classical
  let ν := zeroClassSampleLaw μ A S N
  have hp : ∀ᵐ x : Coordinates (n+3) (S ⊕ Fin N) Ω ∂coordinateMeasureWith ν,
      ∀ p : PairAttachment.Pair (S ⊕ Fin N),
        0 < W.conditionalPairDensity μ (x.1 p.val.1) (x.1 p.val.2)
          (x.2 (PairAttachment.pairFace p)) := by
    apply ae_all_iff.mpr
    intro p
    exact (measurePreserving_pairCoordinate_with (n := n) ν p).quasiMeasurePreserving.ae
      (W.ae_conditionalPairDensity_pos_of_no_common_class μ A hA hzero hstation
        (ν p.val.1) (ν p.val.2) (zeroClassSampleLaw_absolutelyContinuous μ A S N _)
        (zeroClassSampleLaw_absolutelyContinuous μ A S N _)
        (zeroClassSampleLaw_avoids_common_class μ A hA hdisj S N _ _ p.property))
  exact (Measure.quasiMeasurePreserving_fst (μ := coordinateMeasureWith ν)
    (ν := Measure.pi fun _ : EdgeSet (n+3) (S ⊕ Fin N) => (volume : Measure I))).ae hp

end SingletonTransfer.Structure.Hypergraphon
