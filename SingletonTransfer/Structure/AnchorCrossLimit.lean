module

public import SingletonTransfer.Structure.AnchorCrossTests
public import SingletonTransfer.Structure.AnchorDataLimit
public import SingletonTransfer.Structure.KernelCrossRule

/-!
# Vanishing expected cross-part edit loss

On a witness, the recovered labels are exactly the true root labels up to a
permutation.  Every tested tuple meeting a root has deterministic kernel value
zero or one according to the join rule.  Its genuine edge coin therefore
produces that rule almost surely, giving a zero limiting local error.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.AnchorWitnessSampling

open KGraph Hypergraphon MeasureTheory Filter
open scoped BigOperators Topology unitInterval
attribute [local instance] Classical.propDecidable

universe u
variable {r q : ℕ} {Ω : Type u} [MeasurableSpace Ω]

def freshFullEdgeSet (r q : ℕ) : EdgeSet (r + 3) (FreshVertex q (Fin (r + 3))) :=
  ⟨(freshFullEdge r q).val, (freshGraph (edgeGraph (r + 3))).uniform _ (freshFullEdge r q).property⟩

theorem crossTest_kernelJoin_eq_zero (W : Hypergraphon (r + 3) Ω) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (b w : ℝ) (hb : 0 ≤ b) (hw : 0 < w)
    (hmass : b + (q : ℝ) * w = 1) (hq : r + 3 ≤ q)
    (x : SampleSpace (r + 3) (FreshVertex q (Fin (r + 3))) (KernelJoinVertex q Ω))
    (hc : (x.2 (freshFullEdgeSet r q) : ℝ) < 1) :
    crossTest r q ((W.kernelJoin q).sampleThresholdBits (kernelJoinMeasure μ q b w)
      (freshGraph (edgeGraph (r + 3))) (freshEndpoints q)
      ((((q - 2).descFactorial (r + 1) : ℝ) * w ^ (r + 1)) / 2) x) = 0 := by
  let bits := (W.kernelJoin q).sampleThresholdBits (kernelJoinMeasure μ q b w)
    (freshGraph (edgeGraph (r + 3))) (freshEndpoints q)
    ((((q - 2).descFactorial (r + 1) : ℝ) * w ^ (r + 1)) / 2) x
  change crossTest r q bits = 0
  by_cases hwit : freshWitness bits
  · by_cases hroot : TupleRootMeeting (freshLabel bits)
    · obtain ⟨perm, ha, _hu⟩ := (labelWitness_iff _ _).mp
        ((freshWitness_kernelJoin W μ b w hb hw hmass hq _ x).mp hwit)
      have hl : freshLabel bits = fun i => permutedRootLabel perm (x.1.1 (Sum.inr i)).2 := by
        funext i
        exact freshLabel_kernelJoin_of_rootLabels W μ b w hb hw hmass hq _ x perm ha i
      have hvalue : (W.kernelJoin q).edgeValue (freshFullEdgeSet r q) x.1 =
          if TupleRootDistinct (freshLabel bits) then 1 else 0 := by
        rw [(W.kernelJoin q).edgeValue_eq_of_enumeration (freshFullEdgeSet r q)
          (freshEmbedding q) (by rfl) x.1]
        rw [hl]
        exact kernelJoin_value_rootRule W (restrict (freshEmbedding q) x.1) perm
          (by simpa only [hl, restrict, freshEmbedding, Function.Embedding.coeFn_mk] using hroot)
      have h01 : (W.kernelJoin q).edgeValue (freshFullEdgeSet r q) x.1 = 0 ∨
          (W.kernelJoin q).edgeValue (freshFullEdgeSet r q) x.1 = 1 := by
        rw [hvalue]
        split
        · exact Or.inr rfl
        · exact Or.inl rfl
      have hedge := sampleEdgeIndicator_eq_of_zero_or_one (W.kernelJoin q)
        (freshFullEdgeSet r q) x hc h01
      have hbit : (if bits (Sum.inl (freshFullEdge r q)) = true then (1 : ℝ) else 0) =
          if TupleRootDistinct (freshLabel bits) then 1 else 0 := by
        change (if decide ((W.kernelJoin q).sampleEdgeIndicator (freshFullEdgeSet r q).val x = 1) = true
          then (1 : ℝ) else 0) = _
        rw [hedge, hvalue]
        by_cases hd : TupleRootDistinct (freshLabel bits) <;> simp [hd]
      simp only [crossTest, ite_eq_left hwit, tupleRuleError, ite_eq_left hroot, hbit, sub_self]
      norm_num
    · simp only [crossTest, ite_eq_left hwit, tupleRuleError, ite_eq_right hroot]
  · simp only [crossTest, ite_eq_right hwit]

theorem sampleLocalTest_kernelJoin_cross (W : Hypergraphon (r + 3) Ω)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (b w : ℝ) (hb : 0 ≤ b) (hw : 0 < w)
    (hmass : b + (q : ℝ) * w = 1) (hq : r + 3 ≤ q) :
    (W.kernelJoin q).sampleLocalTest (kernelJoinMeasure μ q b w)
      (freshGraph (edgeGraph (r + 3))) (freshEndpoints q)
      ((((q - 2).descFactorial (r + 1) : ℝ) * w ^ (r + 1)) / 2) (crossTest r q) = 0 := by
  let := kernelJoinLabelMeasure_probability (q := q) b w hb hw.le hmass
  apply integral_eq_zero_of_ae
  filter_upwards [edgeCoin_lt_one_ae (kernelJoinMeasure μ q b w) (freshFullEdgeSet r q)] with x hx
  exact crossTest_kernelJoin_eq_zero W μ b w hb hw hmass hq x hx

/-- The actual witness-weighted labelled cross-part edit distance vanishes. -/
theorem tendsto_anchorWeightedEdit (W : Hypergraphon (r + 3) Ω)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (b w : ℝ) (hb : 0 ≤ b) (hw : 0 < w)
    (hmass : b + (q : ℝ) * w = 1) (hq : r + 3 ≤ q)
    (N : ℕ → ℕ) (G : (j : ℕ) → KGraph (r + 3) (Fin (N j)))
    (hN : Tendsto N atTop atTop)
    (hG : ∀ B : FiniteGraph (r + 3), Tendsto (fun j => finiteHomDensity B (G j)) atTop
      (nhds ((W.kernelJoin q).homDensity (kernelJoinMeasure μ q b w) B.2))) :
    Tendsto (fun j => anchorWeightedLoss (G j)
      ((((q - 2).descFactorial (r + 1) : ℝ) * w ^ (r + 1)) / 2)
      (fun a : Fin q → Fin (N j) => labeledEditDistance (G j)
        (partitionJoin (anchorLabel (G j)
          ((((q - 2).descFactorial (r + 1) : ℝ) * w ^ (r + 1)) / 2) a) (G j))))
      atTop (nhds 0) := by
  have ht := W.tendsto_finiteLocalTest_kernelJoin μ b w hb hw hmass hq
    (freshGraph (edgeGraph (r + 3))) (freshEndpoints q) N G hN hG (crossTest r q)
  rw [sampleLocalTest_kernelJoin_cross W μ b w hb hw hmass hq] at ht
  apply squeeze_zero _ (fun j => anchorWeightedEdit_le_crossTest (G j) _) ht
  intro j
  exact anchorWeightedLoss_nonneg (G j) _ _ (fun a =>
    mul_nonneg editScale_nonneg (Nat.cast_nonneg _))

end SingletonTransfer.Structure.AnchorWitnessSampling
