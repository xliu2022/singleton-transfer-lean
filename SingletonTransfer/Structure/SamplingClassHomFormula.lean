module

public import SingletonTransfer.Structure.SamplingClassHomIntegrand

/-! # The classified original kernel and its genuine join have the same profile -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.Hypergraphon

open MeasureTheory ProbabilityTheory Sampling Set Palette KGraph
open scoped BigOperators unitInterval

universe u v
variable {n q : ℕ} {Ω : Type u} [MeasurableSpace Ω]
variable {V : Type v} [Fintype V] [DecidableEq V]

attribute [local instance] Classical.propDecidable

/-- The actual finite conditional-mixture formula proves equality of every
homomorphism density with the genuine measurable join of the residual kernel. -/
theorem homDensity_eq_kernelJoin_of_cell_rule
    (W : Hypergraphon (n+3) Ω) (G : KGraph (n+3) V)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : Fin q → Set Ω)
    (hA : ∀ i, MeasurableSet (A i)) (hpos : ∀ i, 0 < μ (A i))
    (hdisj : Pairwise (fun i j => Disjoint (A i) (A j)))
    (hq : 0 < q) {center : ℝ} (hc : center ∈ Ioo (0 : ℝ) 1)
    (hmasses : ∀ i, μ.real (A i) = center/q)
    (hrule : ∀ᵐ x : Coordinates (n+3) (Fin (n+3)) Ω ∂coordinateMeasure μ,
      W.value x = if HasZeroClass A x.1 then
        (if DistinctZeroClasses A x.1 then 1 else 0) else W.value x) :
    W.homDensity μ G = (W.kernelJoin q).homDensity
      (kernelJoinMeasure μ[|zeroClassResidual A] q (1-center) (center/q)) G := by
  have hRmass := zeroClassResidual_mass hq μ A hA hdisj hmasses
  have hR : μ (zeroClassResidual A) ≠ 0 := by
    intro hh
    have hz : μ.real (zeroClassResidual A) = 0 := by simp [measureReal_def, hh]
    rw [hRmass] at hz
    linarith only [hc.2, hz]
  let : IsProbabilityMeasure μ[|zeroClassResidual A] := cond_isProbabilityMeasure hR
  let : ∀ l, IsProbabilityMeasure (zeroClassConditionalLaw μ A l) :=
    zeroClassConditionalLaw_probability μ A hpos hR
  let weights := kernelJoinLabelWeight q (1-center) (center/q)
  let ν := zeroClassConditionalLaw μ A
  have hb : 0 ≤ 1-center := (sub_pos.mpr hc.2).le
  have hw : 0 ≤ center / (q : ℝ) := div_nonneg hc.1.le (Nat.cast_nonneg q)
  have hmass : (1-center) + (q : ℝ) * (center/q) = 1 := by
    have hqne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq)
    field_simp
    ring
  have hweights (l : JoinLabel q) : 0 ≤ weights l := by cases l <;> assumption
  have hmix : mixtureMeasure weights ν = μ :=
    mixtureMeasure_zeroClassCells_eq μ A hA hdisj hmasses hRmass
  have hleft : W.homDensity μ G = ∑ f : V → JoinLabel q, (∏ v, weights (f v)) *
      ∫ x, W.homIntegrand G x ∂coordinateMeasureWith (fun v => ν (f v)) := by
    change (∫ x, W.homIntegrand G x ∂coordinateMeasure μ) = _
    rw [← hmix]
    exact integral_coordinateMeasure_mixtureMeasure weights hweights ν (W.measurable_homIntegrand G)
      (fun x => ⟨W.homIntegrand_nonneg G x, W.homIntegrand_le_one G x⟩)
  rw [hleft, W.kernelJoin_homDensity G μ[|zeroClassResidual A] (1-center) (center/q) hb hw hmass]
  let e : (V → Option (Fin q)) ≃ (V → JoinLabel q) :=
    Equiv.piCongrRight (fun _ => (kernelJoinOptionEquiv q).symm)
  rw [← e.sum_comp]
  apply Finset.sum_congr rfl
  intro l _
  have hel : e l = (kernelJoinOptionEquiv q).symm ∘ l := rfl
  rw [hel]
  simp only [ν, Function.comp_apply]
  rw [W.integral_homIntegrand_conditional_cells G μ A hA hdisj hrule l]
  have hwgt : (∏ v, weights ((kernelJoinOptionEquiv q).symm (l v))) =
      ∏ v, rootLabelWeight (1-center) (center/q) (l v) := by
    apply Finset.prod_congr rfl
    intro v _
    cases l v <;> rfl
  rw [hwgt]
  split <;> simp_all

omit [Fintype V] [DecidableEq V] in
/-- Equality of the entire actual homomorphism profile, with each side
formed from its genuine vertex law and shared-coordinate kernel. -/
theorem homProfile_eq_kernelJoin_of_cell_rule
    (W : Hypergraphon (n+3) Ω) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Fin q → Set Ω) (hA : ∀ i, MeasurableSet (A i)) (hpos : ∀ i, 0 < μ (A i))
    (hdisj : Pairwise (fun i j => Disjoint (A i) (A j)))
    (hq : 0 < q) {center : ℝ} (hc : center ∈ Ioo (0 : ℝ) 1)
    (hmasses : ∀ i, μ.real (A i) = center/q)
    [IsProbabilityMeasure μ[|zeroClassResidual A]]
    [IsProbabilityMeasure (kernelJoinLabelMeasure q (1-center) (center/q))]
    (hrule : ∀ᵐ x : Coordinates (n+3) (Fin (n+3)) Ω ∂coordinateMeasure μ,
      W.value x = if HasZeroClass A x.1 then
        (if DistinctZeroClasses A x.1 then 1 else 0) else W.value x) :
    W.homProfile μ = (W.kernelJoin q).homProfile
      (kernelJoinMeasure μ[|zeroClassResidual A] q (1-center) (center/q)) := by
  funext G
  apply Subtype.ext
  exact W.homDensity_eq_kernelJoin_of_cell_rule G.2 μ A hA hpos hdisj hq hc hmasses hrule

end SingletonTransfer.Structure.Hypergraphon
