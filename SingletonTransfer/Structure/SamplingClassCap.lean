module

public import SingletonTransfer.Structure.SamplingClassCells
public import SingletonTransfer.Structure.SamplingResidualFree
public import SingletonTransfer.Structure.SamplingGeneralBound

/-! # Equality in the actual finite-cell density bound -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.Hypergraphon

open MeasureTheory ProbabilityTheory Sampling Set Palette WeightedKernel
open scoped BigOperators unitInterval

universe u
variable {n q : ℕ} {Ω : Type u} [MeasurableSpace Ω]

attribute [local instance] Classical.propDecidable

/-- Repeating a root cell in the conditional mixture has zero actual edge integral. -/
theorem averagedEdgeValue_zero_of_repeated_cell (W : Hypergraphon (n+3) Ω)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : Fin q → Set Ω)
    (hA : ∀ i, MeasurableSet (A i))
    (hzero : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ,
      W.pairKernel μ x y = 0 ↔ ∃ i, x ∈ A i ∧ y ∈ A i)
    [∀ l, IsProbabilityMeasure (zeroClassConditionalLaw μ A l)]
    (f : Fin (n+3) → JoinLabel q) (hnot : ¬DistinctRoots f) :
    W.averagedEdgeValue (zeroClassConditionalLaw μ A) f = 0 := by
  simp only [DistinctRoots, not_forall] at hnot
  obtain ⟨a, b, r, ha, hb, hab⟩ := hnot
  apply integral_eq_zero_of_ae
  apply W.ae_value_zero_of_laws_in_same_class μ A hA hzero
    (fun a => zeroClassConditionalLaw μ A (f a))
    (fun a => zeroClassConditionalLaw_absolutelyContinuous μ A (f a)) r a b hab
  · simpa only [ha, zeroClassConditionalLaw, zeroClassCell, Sum.elim_inr] using ae_cond_mem (μ := μ) (hA r)
  · simpa only [hb, zeroClassConditionalLaw, zeroClassCell, Sum.elim_inr] using ae_cond_mem (μ := μ) (hA r)

theorem averagedEdgeValue_allData (W : Hypergraphon (n+3) Ω)
    (μ : Measure Ω) (A : Fin q → Set Ω)
    (f : Fin (n+3) → JoinLabel q) (hnot : ¬HasRoot f) :
    W.averagedEdgeValue (zeroClassConditionalLaw μ A) f = W.edgeDensity μ[|zeroClassResidual A] := by
  rw [(joinLabel_not_hasRoot_iff f).mp hnot]
  rfl

/-- At the extremal density every positive finite-cell contribution attains
its upper bound. This includes the all-data contribution and every admissible
root-containing contribution. -/
theorem conditionalCell_means_eq_labelRule (W : Hypergraphon (n+3) Ω)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : Fin q → Set Ω)
    (hA : ∀ i, MeasurableSet (A i)) (hpos : ∀ i, 0 < μ (A i))
    (hdisj : Pairwise (fun i j => Disjoint (A i) (A j)))
    (hzero : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ,
      W.pairKernel μ x y = 0 ↔ ∃ i, x ∈ A i ∧ y ∈ A i)
    (hq : 0 < q) {center α : ℝ} (hc : center ∈ Ioo (0 : ℝ) 1)
    (hmasses : ∀ i, μ.real (A i) = center / q)
    (hdata : W.edgeDensity μ[|zeroClassResidual A] ≤ α)
    (hext : W.edgeDensity μ = phiObjective q (n+3) α center) :
    ∀ f : Fin (n+3) → JoinLabel q,
      W.averagedEdgeValue (zeroClassConditionalLaw μ A) f =
        if HasRoot f then (if DistinctRoots f then 1 else 0) else α := by
  have hRmass := zeroClassResidual_mass hq μ A hA hdisj hmasses
  have hR : μ (zeroClassResidual A) ≠ 0 := by
    intro h
    have hz : μ.real (zeroClassResidual A) = 0 := by simp [measureReal_def, h]
    rw [hRmass] at hz
    linarith only [hc.2, hz]
  let ν := zeroClassConditionalLaw μ A
  let : ∀ l, IsProbabilityMeasure (ν l) := zeroClassConditionalLaw_probability μ A hpos hR
  let weights := kernelJoinLabelWeight q (1-center) (center/q)
  have hwpos (l : JoinLabel q) : 0 < weights l := by
    cases l
    · exact sub_pos.mpr hc.2
    · exact div_pos hc.1 (Nat.cast_pos.mpr hq)
  have hw : IsProbabilityWeight weights := by
    refine ⟨fun l => (hwpos l).le, ?_⟩
    simp only [weights, kernelJoinLabelWeight, Fintype.sum_sum_type, Sum.elim_inl,
      Sum.elim_inr, Finset.sum_const, Finset.card_univ, Fintype.card_unit, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_one, one_mul]
    have hqne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq)
    field_simp
    ring
  have hmix : mixtureMeasure weights ν = μ :=
    mixtureMeasure_zeroClassCells_eq μ A hA hdisj hmasses hRmass
  let cap (f : Fin (n+3) → JoinLabel q) : ℝ :=
    if HasRoot f then (if DistinctRoots f then 1 else 0) else α
  have hle (f : Fin (n+3) → JoinLabel q) : W.averagedEdgeValue ν f ≤ cap f := by
    by_cases hr : HasRoot f
    · by_cases hd : DistinctRoots f
      · simpa only [cap, hr, hd, ite_true] using (W.averagedEdgeValue_range ν f).2
      · simp only [cap, hr, hd, ite_true, ite_false]
        rw [W.averagedEdgeValue_zero_of_repeated_cell μ A hA hzero f hd]
    · simp only [cap, hr, ite_false]
      rw [W.averagedEdgeValue_allData μ A f hr]
      exact hdata
  have hsum : W.edgeDensity μ = ∑ f : Fin (n+3) → JoinLabel q,
      (∏ a, weights (f a)) * W.averagedEdgeValue ν f := by
    have he := W.edgeDensity_mixtureMeasure weights hw ν
    rw [hmix] at he
    exact he
  have hcap : (∑ f : Fin (n+3) → JoinLabel q, (∏ a, weights (f a)) * cap f) =
      phiObjective q (n+3) α center := sum_kernelJoin_labelRule_phiObjective center α
  have hnonneg (f : Fin (n+3) → JoinLabel q) (_ : f ∈ Finset.univ) :
      0 ≤ (∏ a, weights (f a)) * (cap f - W.averagedEdgeValue ν f) :=
    mul_nonneg (Finset.prod_nonneg (fun a _ => (hwpos (f a)).le)) (sub_nonneg.mpr (hle f))
  have hsumzero : (∑ f : Fin (n+3) → JoinLabel q,
      (∏ a, weights (f a)) * (cap f - W.averagedEdgeValue ν f)) = 0 := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, hcap, ← hsum, hext, sub_self]
  intro f
  have hz := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsumzero f (Finset.mem_univ _)
  have hp : 0 < ∏ a, weights (f a) := Finset.prod_pos (fun a _ => hwpos (f a))
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (ne_of_gt hp))).symm

end SingletonTransfer.Structure.Hypergraphon
