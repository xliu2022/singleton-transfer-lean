module

public import SingletonTransfer.Structure.SamplingExtremalClasses

/-! # The residual mass and full finite class samples -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.Hypergraphon

open MeasureTheory Set
open scoped BigOperators

universe u v
variable {Ω : Type u} [MeasurableSpace Ω]
variable {J : Type v} [Fintype J]

attribute [local instance] Classical.propDecidable

omit [MeasurableSpace Ω] in
theorem zeroClassTruncation_univ (A : J → Set Ω) :
    zeroClassTruncation A Finset.univ = Set.univ := by
  have he : (⋃ i : (Finset.univ : Finset J), A i.val) = ⋃ i : J, A i := by
    ext x
    simp
  simp only [zeroClassTruncation, he, zeroClassResidual, compl_union_self]

/-- Once the `q` equal zero classes are identified, the residual mass is
the positive optimizing data mass `1 - center`. -/
theorem zeroClassResidual_mass {q : ℕ} (hq : 0 < q)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : Fin q → Set Ω)
    (hA : ∀ i, MeasurableSet (A i))
    (hdisj : Pairwise (fun i j => Disjoint (A i) (A j)))
    {center : ℝ} (hmass : ∀ i, μ.real (A i) = center / q) :
    μ.real (zeroClassResidual A) = 1 - center := by
  have hsum := zeroClassTruncation_mass μ A hA hdisj Finset.univ
  rw [zeroClassTruncation_univ, probReal_univ] at hsum
  simp only [hmass, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
    Fintype.card_fin, nsmul_eq_mul] at hsum
  have hqne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq)
  have he : (q : ℝ) * (center / q) = center := by field_simp
  rw [he] at hsum
  linarith only [hsum]

/-- With all classes retained, each class label has its exact original mass. -/
theorem zeroClassSampleWeight_univ_inl
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : J → Set Ω) (N : ℕ)
    (i : (Finset.univ : Finset J)) :
    zeroClassSampleWeight μ A Finset.univ N (Sum.inl i) = μ.real (A i.val) := by
  simp only [zeroClassSampleWeight, Sum.elim_inl, zeroClassTruncation_univ,
    probReal_univ, div_one]

end SingletonTransfer.Structure.Hypergraphon
