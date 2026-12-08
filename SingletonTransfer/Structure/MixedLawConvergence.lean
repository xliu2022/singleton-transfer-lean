module

public import SingletonTransfer.Structure.KernelMixedLaw
public import SingletonTransfer.Structure.ThresholdConvergence

/-!
# Joint-law convergence and the pair-degree threshold test

The finite law and the kernel sampling law are actual push-forwards to the
same compact cube.  Their exact monomial identities, ordinary homomorphism
convergence, and compact moment determinacy prove the first assertion of
Lemma 4.1.  The second follows from the genuine conditional-pair gap.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Structure.Hypergraphon

open MeasureTheory Filter
open scoped BigOperators Topology unitInterval

universe u v w
variable {r : ℕ} {V : Type u} {T : Type v}
  [Fintype V] [Fintype T] [DecidableEq V] [DecidableEq T]
variable {Ω : Type w} [MeasurableSpace Ω]

/-- Lemma 4.1: homomorphism convergence gives the actual joint distribution
of any fixed finite collection of edge indicators and pair degrees. -/
theorem tendsto_finiteMixedLaw (W : Hypergraphon (r + 3) Ω) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A : KGraph (r + 3) V)
    (endpoints : T → MomentAttachment.Pair V)
    (N : ℕ → ℕ) (G : (j : ℕ) → KGraph (r + 3) (Fin (N j)))
    (hN : Tendsto N atTop atTop)
    (hG : ∀ B : FiniteGraph (r + 3),
      Tendsto (fun j => finiteHomDensity B (G j)) atTop (nhds (W.homDensity μ B.2))) :
    Tendsto (fun j => finiteMixedLawTotal A endpoints (G j)) atTop
      (nhds (W.sampleMixedLaw μ A endpoints)) := by
  apply CompactMoments.tendsto_of_moments
  intro powers
  rw [W.integral_monomial_sampleMixedLaw μ A endpoints powers]
  have h := W.tendsto_finiteMixedMoment μ A (mixedEdgeExponent A powers) endpoints
    (fun i => powers (Sum.inr i)) N G hN hG
  apply h.congr'
  filter_upwards [hN.eventually (eventually_ge_atTop 1)] with j hj
  have hj0 : 0 < N j := by omega
  rw [finiteMixedLawTotal_pos A endpoints (G j) hj0]
  exact (integral_monomial_finiteMixedLaw A endpoints (G j) hj0 powers).symm

/-- The pair-coordinate positions in the joint edge/pair array. -/
def pairObservableIndices (A : KGraph (r + 3) V) : Finset (A.edges ⊕ T) :=
  Finset.univ.image Sum.inr

/-- A conditional-pair gap transfers to the actual observable probability law. -/
theorem sampleMixedLaw_pair_gap (W : Hypergraphon (r + 3) Ω) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A : KGraph (r + 3) V)
    (endpoints : T → MomentAttachment.Pair V) (κ : ℝ)
    (hgap : ∀ᵐ x : Coordinates (r + 3) V Ω ∂coordinateMeasure μ, ∀ i : T,
      W.conditionalPairDensity μ (x.1 (endpoints i).val.1) (x.1 (endpoints i).val.2)
        (x.2 (MomentAttachment.pairFace endpoints i)) = 0 ∨
      κ ≤ W.conditionalPairDensity μ (x.1 (endpoints i).val.1) (x.1 (endpoints i).val.2)
        (x.2 (MomentAttachment.pairFace endpoints i))) :
    ∀ᵐ x : A.edges ⊕ T → I ∂(W.sampleMixedLaw μ A endpoints : Measure (A.edges ⊕ T → I)),
      ∀ i ∈ pairObservableIndices (T := T) A, (x i : ℝ) = 0 ∨ κ ≤ (x i : ℝ) := by
  have hfst : (sampleMeasure (k := r + 3) (V := V) μ).map Prod.fst = coordinateMeasure μ :=
    measurePreserving_fst.map_eq
  have hraw := hgap
  rw [← hfst] at hraw
  have hsample := ae_of_ae_map (μ := sampleMeasure (k := r + 3) (V := V) μ)
    measurable_fst.aemeasurable hraw
  have hmeas : MeasurableSet {x : A.edges ⊕ T → I |
      ∀ i ∈ pairObservableIndices (T := T) A, (x i : ℝ) = 0 ∨ κ ≤ (x i : ℝ)} := by
    simp only [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro i
    apply MeasurableSet.iInter
    intro _
    have hi : Measurable (fun x : A.edges ⊕ T → I => (x i : ℝ)) :=
      (measurable_pi_apply i).subtype_val
    exact (measurableSet_eq_fun hi (measurable_const : Measurable (fun _ : A.edges ⊕ T → I => (0 : ℝ)))).union
      (measurableSet_le (measurable_const : Measurable (fun _ : A.edges ⊕ T → I => κ)) hi)
  change ∀ᵐ x ∂(sampleMeasure μ).map (W.sampleMixedArray μ A endpoints), _
  apply (ae_map_iff (W.measurable_sampleMixedArray μ A endpoints).aemeasurable hmeas).mpr
  filter_upwards [hsample] with x hx
  intro i hi
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
  exact hx j

/-- Lemma 4.1 with the manuscript's test `d < κ/2`: all edge indicators are
retained, and every selected pair degree is replaced by its low-degree indicator. -/
theorem tendsto_thresholded_finiteMixedLaw (W : Hypergraphon (r + 3) Ω) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A : KGraph (r + 3) V)
    (endpoints : T → MomentAttachment.Pair V)
    (N : ℕ → ℕ) (G : (j : ℕ) → KGraph (r + 3) (Fin (N j)))
    (hN : Tendsto N atTop atTop)
    (hG : ∀ B : FiniteGraph (r + 3),
      Tendsto (fun j => finiteHomDensity B (G j)) atTop (nhds (W.homDensity μ B.2)))
    {κ : ℝ} (hκ : 0 < κ)
    (hgap : ∀ᵐ x : Coordinates (r + 3) V Ω ∂coordinateMeasure μ, ∀ i : T,
      W.conditionalPairDensity μ (x.1 (endpoints i).val.1) (x.1 (endpoints i).val.2)
        (x.2 (MomentAttachment.pairFace endpoints i)) = 0 ∨
      κ ≤ W.conditionalPairDensity μ (x.1 (endpoints i).val.1) (x.1 (endpoints i).val.2)
        (x.2 (MomentAttachment.pairFace endpoints i))) :
    Tendsto (fun j => (finiteMixedLawTotal A endpoints (G j)).map
      (CompactMoments.threshold (pairObservableIndices (T := T) A) (κ / 2))) atTop
      (nhds ((W.sampleMixedLaw μ A endpoints).map
        (CompactMoments.threshold (pairObservableIndices (T := T) A) (κ / 2)))) :=
  CompactMoments.tendsto_threshold_map_of_gap
    (W.tendsto_finiteMixedLaw μ A endpoints N G hN hG) _ hκ
    (W.sampleMixedLaw_pair_gap μ A endpoints κ hgap)

end SingletonTransfer.Structure.Hypergraphon
