module

public import SingletonTransfer.Structure.AnchorWitnessTests

/-!
# Positive limiting probability of the actual anchor witness

The limit is computed for the genuine joined vertex law.  All latent vertex
and face coordinates and all sampled edge coins are integrated out; the
remaining finite label count is exactly `q! * w^(2q)`.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.AnchorWitnessSampling

open KGraph Hypergraphon Sampling MeasureTheory Filter
open scoped BigOperators Topology unitInterval
attribute [local instance] Classical.propDecidable

universe u
variable {r q : ℕ} {Ω : Type u} [MeasurableSpace Ω]

theorem truth_kernelJoin (W : Hypergraphon (r + 3) Ω) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (b w : ℝ) (hb : 0 ≤ b) (hw : 0 < w)
    (hmass : b + (q : ℝ) * w = 1) (hq : r + 3 ≤ q)
    (x : SampleSpace (r + 3) (Vertex q) (KernelJoinVertex q Ω)) :
    Truth (fun p => (W.kernelJoin q).sampleThresholdBits (kernelJoinMeasure μ q b w)
      (KGraph.empty (r + 3) (Vertex q)) (pairEndpoints q)
      ((((q - 2).descFactorial (r + 1) : ℝ) * w ^ (r + 1)) / 2) x (Sum.inr p)) ↔
      LabelWitness (fun i => (x.1.1 (Sum.inl i)).2) (fun i => (x.1.1 (Sum.inr i)).2) := by
  simp only [Truth, sampleThresholdBits, pairEndpoints, LabelWitness]
  constructor
  · rintro ⟨ha, hp⟩
    constructor
    · intro i
      exact (W.kernelJoin_conditionalPairDensity_lt_half_iff μ b w hb hw hmass hq _ _ _).mp
        (of_decide_eq_true (ha i))
    · intro i j hij hs
      exact (of_decide_eq_false (hp ⟨(i, j), hij⟩))
        ((W.kernelJoin_conditionalPairDensity_lt_half_iff μ b w hb hw hmass hq _ _ _).mpr hs)
  · rintro ⟨ha, hp⟩
    constructor
    · intro i
      exact decide_eq_true
        ((W.kernelJoin_conditionalPairDensity_lt_half_iff μ b w hb hw hmass hq _ _ _).mpr (ha i))
    · intro p
      apply decide_eq_false
      intro h
      exact hp p.val.1 p.val.2 p.property
        ((W.kernelJoin_conditionalPairDensity_lt_half_iff μ b w hb hw hmass hq _ _ _).mp h)

theorem sampleLocalTest_kernelJoin_witness (W : Hypergraphon (r + 3) Ω)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (b w : ℝ) (hb : 0 ≤ b) (hw : 0 < w)
    (hmass : b + (q : ℝ) * w = 1) (hq : r + 3 ≤ q) :
    (W.kernelJoin q).sampleLocalTest (kernelJoinMeasure μ q b w)
      (KGraph.empty (r + 3) (Vertex q)) (pairEndpoints q)
      ((((q - 2).descFactorial (r + 1) : ℝ) * w ^ (r + 1)) / 2) (test r q) =
        (q.factorial : ℝ) * w ^ (2 * q) := by
  let := kernelJoinLabelMeasure_probability (q := q) b w hb hw.le hmass
  let f : Coordinates (r + 3) (Vertex q) (KernelJoinVertex q Ω) → ℝ := fun x =>
    if LabelWitness (fun i => (x.1 (Sum.inl i)).2) (fun i => (x.1 (Sum.inr i)).2) then 1 else 0
  have hf : Integrable f (coordinateMeasure (kernelJoinMeasure μ q b w)) := by
    have hm : Measurable (fun x : Coordinates (r + 3) (Vertex q) (KernelJoinVertex q Ω) =>
        fun v => (x.1 v).2) := by fun_prop
    apply integrable_of_range_unit
    · exact measurable_const.ite
        (hm (MeasurableSet.of_discrete (s := {l : Vertex q → JoinLabel q |
          LabelWitness (fun i => l (Sum.inl i)) (fun i => l (Sum.inr i))}))) measurable_const
    · intro x
      dsimp only [f]
      split <;> norm_num
  calc
    _ = ∫ x, f x.1 ∂sampleMeasure (kernelJoinMeasure μ q b w) := by
      apply integral_congr_ae
      apply ae_of_all
      intro x
      simp only [test, truth_kernelJoin W μ b w hb hw hmass hq, f]
    _ = ∫ x, f x ∂coordinateMeasure (kernelJoinMeasure μ q b w) := by
      rw [sampleMeasure, integral_fun_fst]
      simp
    _ = ∑ l : Vertex q → JoinLabel q, (∏ v, kernelJoinLabelWeight q b w (l v)) *
        (if LabelWitness (fun i => l (Sum.inl i)) (fun i => l (Sum.inr i)) then (1 : ℝ) else 0) := by
      rw [integral_kernelJoin_split μ b w hb hw.le f hf]
      apply Finset.sum_congr rfl
      intro l _
      congr 1
      by_cases hl : LabelWitness (fun i => l (Sum.inl i)) (fun i => l (Sum.inr i)) <;>
        simp [f, kernelJoinGlue, hl]
    _ = _ := sum_witnessLabel_weights b w

/-- The actual finite witness events converge to the positive manuscript probability. -/
theorem tendsto_anchorWitnessProbability (W : Hypergraphon (r + 3) Ω)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (b w : ℝ) (hb : 0 ≤ b) (hw : 0 < w)
    (hmass : b + (q : ℝ) * w = 1) (hq : r + 3 ≤ q)
    (N : ℕ → ℕ) (G : (j : ℕ) → KGraph (r + 3) (Fin (N j)))
    (hN : Tendsto N atTop atTop)
    (hG : ∀ B : FiniteGraph (r + 3), Tendsto (fun j => finiteHomDensity B (G j)) atTop
      (nhds ((W.kernelJoin q).homDensity (kernelJoinMeasure μ q b w) B.2))) :
    Tendsto (fun j => anchorWitnessProbability (q := q) (G j)
      ((((q - 2).descFactorial (r + 1) : ℝ) * w ^ (r + 1)) / 2)) atTop
        (nhds ((q.factorial : ℝ) * w ^ (2 * q))) := by
  let := kernelJoinLabelMeasure_probability (q := q) b w hb hw.le hmass
  have hgap : ∀ᵐ x : Coordinates (r + 3) (Vertex q) (KernelJoinVertex q Ω)
      ∂coordinateMeasure (kernelJoinMeasure μ q b w), ∀ i : PairIndex q,
      (W.kernelJoin q).conditionalPairDensity (kernelJoinMeasure μ q b w)
        (x.1 (pairEndpoints q i).val.1) (x.1 (pairEndpoints q i).val.2)
        (x.2 (MomentAttachment.pairFace (pairEndpoints q) i)) = 0 ∨
      ((q - 2).descFactorial (r + 1) : ℝ) * w ^ (r + 1) ≤
      (W.kernelJoin q).conditionalPairDensity (kernelJoinMeasure μ q b w)
        (x.1 (pairEndpoints q i).val.1) (x.1 (pairEndpoints q i).val.2)
        (x.2 (MomentAttachment.pairFace (pairEndpoints q) i)) := by
    exact ae_of_all _ (fun x i =>
      W.kernelJoin_conditionalPairDensity_zero_or_ge μ b w hb hw.le hmass _ _ _)
  have ht := (W.kernelJoin q).tendsto_finiteLocalTest (kernelJoinMeasure μ q b w)
    (KGraph.empty (r + 3) (Vertex q)) (pairEndpoints q) N G hN hG
    (kernelJoin_pairGap_pos hq hw) hgap (test r q)
  simpa only [finiteLocalTest_eq_witnessProbability,
    sampleLocalTest_kernelJoin_witness W μ b w hb hw hmass hq] using ht

omit [MeasurableSpace Ω] in
theorem anchorWitness_limit_pos (hw : 0 < w) : 0 < (q.factorial : ℝ) * w ^ (2 * q) :=
  mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos q)) (pow_pos hw _)

end SingletonTransfer.Structure.AnchorWitnessSampling
