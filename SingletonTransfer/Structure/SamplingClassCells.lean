module

public import SingletonTransfer.Structure.SamplingFullClasses
public import SingletonTransfer.Structure.HypergraphonJoinDensity

/-! # The actual finite measurable partition and its conditional laws -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.Hypergraphon

open MeasureTheory ProbabilityTheory Sampling Set
open scoped BigOperators unitInterval ENNReal

universe u
variable {q k : ℕ} {Ω : Type u} [MeasurableSpace Ω]

attribute [local instance] Classical.propDecidable

/-- The data cell followed by the actual zero classes. -/
def zeroClassCell (A : Fin q → Set Ω) : JoinLabel q → Set Ω :=
  Sum.elim (fun _ => zeroClassResidual A) A

def zeroClassConditionalLaw (μ : Measure Ω) (A : Fin q → Set Ω)
    (l : JoinLabel q) : Measure Ω := μ[|zeroClassCell A l]

theorem measurableSet_zeroClassCell (A : Fin q → Set Ω) (hA : ∀ i, MeasurableSet (A i))
    (l : JoinLabel q) : MeasurableSet (zeroClassCell A l) := by
  cases l
  · exact measurableSet_zeroClassResidual A hA
  · exact hA _

omit [MeasurableSpace Ω] in
theorem zeroClassCell_pairwiseDisjoint (A : Fin q → Set Ω)
    (hA : Pairwise (fun i j => Disjoint (A i) (A j))) :
    Pairwise (fun l r => Disjoint (zeroClassCell A l) (zeroClassCell A r)) := by
  intro l r hne
  cases l with
  | inl a =>
      cases r with
      | inl b => cases a; cases b; exact (hne rfl).elim
      | inr j =>
          apply disjoint_left.mpr
          intro x hx hj
          exact hx (mem_iUnion.mpr ⟨j, hj⟩)
  | inr i =>
      cases r with
      | inl b =>
          apply disjoint_left.mpr
          intro x hi hx
          exact hx (mem_iUnion.mpr ⟨i, hi⟩)
      | inr j => exact hA (fun h => hne (congrArg Sum.inr h))

omit [MeasurableSpace Ω] in
theorem iUnion_zeroClassCell (A : Fin q → Set Ω) : (⋃ l, zeroClassCell A l) = Set.univ := by
  ext x
  simp only [mem_iUnion, mem_univ, iff_true]
  by_cases hx : ∃ i, x ∈ A i
  · obtain ⟨i, hi⟩ := hx
    exact ⟨Sum.inr i, hi⟩
  · exact ⟨Sum.inl (), fun h => hx (mem_iUnion.mp h)⟩

/-- The positive cells carry genuine conditional probability measures. -/
theorem zeroClassConditionalLaw_probability (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Fin q → Set Ω) (hpos : ∀ i, 0 < μ (A i))
    (hR : μ (zeroClassResidual A) ≠ 0) :
    ∀ l, IsProbabilityMeasure (zeroClassConditionalLaw μ A l) := by
  intro l
  cases l
  · exact cond_isProbabilityMeasure hR
  · exact cond_isProbabilityMeasure (ne_of_gt (hpos _))

theorem zeroClassConditionalLaw_absolutelyContinuous (μ : Measure Ω)
    (A : Fin q → Set Ω) (l : JoinLabel q) : zeroClassConditionalLaw μ A l ≪ μ :=
  cond_absolutelyContinuous

/-- Weighting each actual conditional cell law by its actual cell mass
recovers the original probability measure exactly. -/
theorem mixtureMeasure_zeroClassCells (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Fin q → Set Ω) (hA : ∀ i, MeasurableSet (A i))
    (hdisj : Pairwise (fun i j => Disjoint (A i) (A j))) :
    mixtureMeasure (fun l => μ.real (zeroClassCell A l)) (zeroClassConditionalLaw μ A) = μ := by
  have hs (l : JoinLabel q) :
      ENNReal.ofReal (μ.real (zeroClassCell A l)) • zeroClassConditionalLaw μ A l =
        μ.restrict (zeroClassCell A l) := by
    rw [ofReal_measureReal, zeroClassConditionalLaw]
    ext E hE
    rw [Measure.smul_apply, smul_eq_mul, mul_comm,
      cond_mul_eq_inter (measurableSet_zeroClassCell A hA l) E μ,
      Measure.restrict_apply hE, inter_comm]
  unfold mixtureMeasure
  simp_rw [hs]
  rw [← Measure.sum_fintype, ← Measure.restrict_iUnion (zeroClassCell_pairwiseDisjoint A hdisj)
    (measurableSet_zeroClassCell A hA), iUnion_zeroClassCell, Measure.restrict_univ]

theorem mixtureMeasure_zeroClassCells_eq (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Fin q → Set Ω) (hA : ∀ i, MeasurableSet (A i))
    (hdisj : Pairwise (fun i j => Disjoint (A i) (A j)))
    {center : ℝ} (hmasses : ∀ i, μ.real (A i) = center / q)
    (hRmass : μ.real (zeroClassResidual A) = 1-center) :
    mixtureMeasure (kernelJoinLabelWeight q (1-center) (center/q))
      (zeroClassConditionalLaw μ A) = μ := by
  have hw : kernelJoinLabelWeight q (1-center) (center/q) =
      fun l => μ.real (zeroClassCell A l) := by
    funext l
    cases l
    · exact hRmass.symm
    · exact (hmasses _).symm
  rw [hw, mixtureMeasure_zeroClassCells μ A hA hdisj]

omit [MeasurableSpace Ω] in
/-- A vertex sampled from one cell can belong to a zero class only when
the cell's label is precisely that class. -/
theorem mem_class_iff_cell_label (A : Fin q → Set Ω)
    (hdisj : Pairwise (fun i j => Disjoint (A i) (A j)))
    (l : JoinLabel q) (x : Ω) (hx : x ∈ zeroClassCell A l) (i : Fin q) :
    x ∈ A i ↔ l = Sum.inr i := by
  cases l with
  | inl d =>
      constructor
      · intro hi
        exact (hx (mem_iUnion.mpr ⟨i, hi⟩)).elim
      · intro h
        cases h
  | inr j =>
      constructor
      · intro hi
        by_cases he : j = i
        · exact congrArg Sum.inr he
        · exact (disjoint_left.mp (hdisj he) hx hi).elim
      · intro he
        have := Sum.inr.inj he
        simpa only [zeroClassCell, Sum.elim_inr, this] using hx

/-- Under each actual conditional product law, all positions are in their
assigned cells almost surely. -/
theorem ae_coordinate_mem_zeroClassCells (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Fin q → Set Ω) (hA : ∀ i, MeasurableSet (A i))
    [∀ l, IsProbabilityMeasure (zeroClassConditionalLaw μ A l)]
    (f : Fin k → JoinLabel q) :
    ∀ᵐ x : Coordinates k (Fin k) Ω ∂coordinateMeasureWith
      (fun a => zeroClassConditionalLaw μ A (f a)),
      ∀ a, x.1 a ∈ zeroClassCell A (f a) := by
  apply ae_all_iff.mpr
  intro a
  exact (Measure.quasiMeasurePreserving_fst
    (μ := Measure.pi (fun a => zeroClassConditionalLaw μ A (f a)))
    (ν := Measure.pi (fun _ : AuxFace k (Fin k) => (volume : Measure I)))).ae
    ((measurePreserving_eval (fun a => zeroClassConditionalLaw μ A (f a)) a).quasiMeasurePreserving.ae
      (ae_cond_mem (μ := μ) (measurableSet_zeroClassCell A hA (f a))))

end SingletonTransfer.Structure.Hypergraphon
