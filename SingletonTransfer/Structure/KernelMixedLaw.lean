module

public import SingletonTransfer.Structure.FiniteMixedLaw
public import SingletonTransfer.Structure.HypergraphonMixedMoments

/-!
# The genuine hypergraphon joint law of edges and conditional pair densities

Edges use their shared single fresh edge coins; pair densities use the
underlying old vertex and proper-face coordinates.  Integration over the
edge coins identifies every monomial with the conditional mixed moment.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Structure.Hypergraphon

open MeasureTheory Sampling Function
open scoped BigOperators unitInterval

universe u v w
variable {r : ℕ} {V : Type u} {T : Type v}
  [Fintype V] [Fintype T] [DecidableEq V] [DecidableEq T]
variable {Ω : Type w} [MeasurableSpace Ω]

attribute [local instance] Classical.propDecidable

/-- The actual joint observable array on the hypergraphon sampling space. -/
def sampleMixedArray (W : Hypergraphon (r + 3) Ω) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : KGraph (r + 3) V) (endpoints : T → MomentAttachment.Pair V)
    (x : SampleSpace (r + 3) V Ω) : A.edges ⊕ T → I
  | Sum.inl e => ⟨W.sampleEdgeIndicator e.val x, W.sampleEdgeIndicator_range e.val x⟩
  | Sum.inr i => ⟨W.conditionalPairDensity μ (x.1.1 (endpoints i).val.1)
      (x.1.1 (endpoints i).val.2) (x.1.2 (MomentAttachment.pairFace endpoints i)),
      W.conditionalPairDensity_nonneg _ _ _ _, W.conditionalPairDensity_le_one _ _ _ _⟩

omit [Fintype T] [DecidableEq T] in
@[fun_prop]
theorem measurable_sampleMixedArray (W : Hypergraphon (r + 3) Ω) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A : KGraph (r + 3) V)
    (endpoints : T → MomentAttachment.Pair V) :
    Measurable (W.sampleMixedArray μ A endpoints) := by
  apply Measurable.of_eval
  intro i
  cases i with
  | inl e => exact (W.measurable_sampleEdgeIndicator e.val).subtype_mk
  | inr i =>
    apply Measurable.subtype_mk
    exact (W.measurable_conditionalPairDensity μ).comp
      (show Measurable (fun x : SampleSpace (r + 3) V Ω =>
        ((x.1.1 (endpoints i).val.1, x.1.1 (endpoints i).val.2),
          x.1.2 (MomentAttachment.pairFace endpoints i))) from by fun_prop)

/-- Push forward the full product sample, including its independent edge coins. -/
def sampleMixedLaw (W : Hypergraphon (r + 3) Ω) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : KGraph (r + 3) V) (endpoints : T → MomentAttachment.Pair V) :
    ProbabilityMeasure (A.edges ⊕ T → I) :=
  (sampleMeasure μ).toProbabilityMeasure.map (W.sampleMixedArray μ A endpoints)

omit [Fintype T] [DecidableEq T] in
theorem sampleEdgeIndicator_pow (W : Hypergraphon (r + 3) Ω) (e : Finset V)
    (x : SampleSpace (r + 3) V Ω) (d : ℕ) :
    (W.sampleEdgeIndicator e x) ^ d =
      if d ≠ 0 then W.sampleEdgeIndicator e x else 1 := by
  rw [sampleEdgeIndicator_eq]
  by_cases hd : d = 0
  · simp only [hd, pow_zero, ne_eq, not_true_eq_false, ite_false]
  · simp only [ite_eq_left hd]
    split <;> simp_all

omit [Fintype V] [Fintype T] [DecidableEq T] in
theorem homMapIndicator_refl_eq_prod_edges (W : Hypergraphon (r + 3) Ω)
    (A : KGraph (r + 3) V) (x : SampleSpace (r + 3) V Ω) :
    W.homMapIndicator A (Function.Embedding.refl V) x =
      ∏ e ∈ A.edges, W.sampleEdgeIndicator e x := by
  change (∏ e : A.edges, W.sampleEdgeIndicator (e.val.image id) x) = _
  simp only [Finset.image_id]
  exact Finset.prod_coe_sort A.edges (fun e => W.sampleEdgeIndicator e x)

omit [Fintype T] [DecidableEq T] in
theorem sample_edge_power_product (W : Hypergraphon (r + 3) Ω)
    (A : KGraph (r + 3) V) (powers : A.edges ⊕ T → ℕ) (x : SampleSpace (r + 3) V Ω) :
    (∏ e : A.edges, (W.sampleEdgeIndicator e.val x) ^ powers (Sum.inl e)) =
      W.homMapIndicator (positivePowerPattern A (mixedEdgeExponent A powers))
        (Function.Embedding.refl V) x := by
  calc
    _ = ∏ e : A.edges, (W.sampleEdgeIndicator e.val x) ^ mixedEdgeExponent A powers e.val := by
      apply Finset.prod_congr rfl
      intro e _
      simp only [mixedEdgeExponent, dite_eq_left e.property]
    _ = ∏ e ∈ A.edges, (W.sampleEdgeIndicator e x) ^ mixedEdgeExponent A powers e :=
      Finset.prod_coe_sort A.edges
        (fun e => (W.sampleEdgeIndicator e x) ^ mixedEdgeExponent A powers e)
    _ = ∏ e ∈ A.edges.filter (fun e => mixedEdgeExponent A powers e ≠ 0),
        W.sampleEdgeIndicator e x := by
      rw [Finset.prod_filter]
      apply Finset.prod_congr rfl
      intro e _
      exact W.sampleEdgeIndicator_pow e x _
    _ = _ := (W.homMapIndicator_refl_eq_prod_edges
      (positivePowerPattern A (mixedEdgeExponent A powers)) x).symm

omit [DecidableEq T] in
theorem sampleMixedArray_monomial (W : Hypergraphon (r + 3) Ω) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A : KGraph (r + 3) V)
    (endpoints : T → MomentAttachment.Pair V) (powers : A.edges ⊕ T → ℕ)
    (x : SampleSpace (r + 3) V Ω) :
    (∏ i : A.edges ⊕ T, (W.sampleMixedArray μ A endpoints x i : ℝ) ^ powers i) =
      W.homMapIndicator (positivePowerPattern A (mixedEdgeExponent A powers))
        (Function.Embedding.refl V) x * ∏ i : T,
      W.conditionalPairDensity μ (x.1.1 (endpoints i).val.1) (x.1.1 (endpoints i).val.2)
        (x.1.2 (MomentAttachment.pairFace endpoints i)) ^ powers (Sum.inr i) := by
  rw [Fintype.prod_sum_type]
  change (∏ e : A.edges, (W.sampleEdgeIndicator e.val x) ^ powers (Sum.inl e)) * _ = _
  rw [sample_edge_power_product]
  rfl

omit [DecidableEq T] in
/-- Coin integration identifies each monomial of the actual joint sampling law. -/
theorem integral_monomial_sampleMixedLaw (W : Hypergraphon (r + 3) Ω) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A : KGraph (r + 3) V)
    (endpoints : T → MomentAttachment.Pair V) (powers : A.edges ⊕ T → ℕ) :
    (∫ x : A.edges ⊕ T → I, ∏ i, (x i : ℝ) ^ powers i
      ∂(W.sampleMixedLaw μ A endpoints : Measure (A.edges ⊕ T → I))) =
      W.conditionalMixedMoment μ A (mixedEdgeExponent A powers) endpoints
        (fun i => powers (Sum.inr i)) := by
  let F : SampleSpace (r + 3) V Ω → ℝ :=
    fun x => ∏ i : A.edges ⊕ T, (W.sampleMixedArray μ A endpoints x i : ℝ) ^ powers i
  have hFm : Measurable F := by
    unfold F
    fun_prop
  have hFi : Integrable F (sampleMeasure μ) := by
    apply integrable_of_range_unit hFm
    intro x
    constructor
    · exact Finset.prod_nonneg fun i _ => pow_nonneg (W.sampleMixedArray μ A endpoints x i).property.1 _
    · exact Finset.prod_le_one₀
        (fun i _ => pow_nonneg (W.sampleMixedArray μ A endpoints x i).property.1 _)
        (fun i _ => pow_le_one₀ (W.sampleMixedArray μ A endpoints x i).property.1
          (W.sampleMixedArray μ A endpoints x i).property.2)
  have hm : Measurable (fun x : A.edges ⊕ T → I => ∏ i, (x i : ℝ) ^ powers i) := by
    fun_prop
  unfold sampleMixedLaw
  change (∫ x, (∏ i, (x i : ℝ) ^ powers i)
    ∂(sampleMeasure μ).map (W.sampleMixedArray μ A endpoints)) = _
  rw [integral_map_of_stronglyMeasurable (W.measurable_sampleMixedArray μ A endpoints)
    hm.stronglyMeasurable]
  change (∫ x, F x ∂sampleMeasure μ) = _
  rw [sampleMeasure, integral_prod _ hFi]
  unfold conditionalMixedMoment
  apply integral_congr_ae
  apply ae_of_all
  intro x
  simp_rw [F, W.sampleMixedArray_monomial μ A endpoints powers]
  rw [integral_mul_const, integral_homMapIndicator_coins, restrict_refl]

end SingletonTransfer.Structure.Hypergraphon
