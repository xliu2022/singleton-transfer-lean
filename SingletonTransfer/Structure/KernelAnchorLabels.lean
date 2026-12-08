module

public import SingletonTransfer.Structure.AnchorLabelMoments

/-! # The local recovered labels agree with the true join labels on every witness -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.AnchorWitnessSampling

open KGraph Hypergraphon MeasureTheory
open scoped BigOperators unitInterval
attribute [local instance] Classical.propDecidable

universe u v
variable {r q : ℕ} {U : Type u} [DecidableEq U]
variable {Ω : Type v} [MeasurableSpace Ω]

theorem freshWitness_kernelJoin (W : Hypergraphon (r + 3) Ω) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (b w : ℝ) (hb : 0 ≤ b) (hw : 0 < w)
    (hmass : b + (q : ℝ) * w = 1) (hq : r + 3 ≤ q)
    (A : KGraph (r + 3) (FreshVertex q U))
    (x : SampleSpace (r + 3) (FreshVertex q U) (KernelJoinVertex q Ω)) :
    freshWitness ((W.kernelJoin q).sampleThresholdBits (kernelJoinMeasure μ q b w) A
      (freshEndpoints q) ((((q - 2).descFactorial (r + 1) : ℝ) * w ^ (r + 1)) / 2) x) ↔
      LabelWitness (fun i => (x.1.1 (Sum.inl (Sum.inl i))).2)
        (fun i => (x.1.1 (Sum.inl (Sum.inr i))).2) := by
  simp only [freshWitness, Truth, sampleThresholdBits, freshEndpoints, pairEndpoints, LabelWitness]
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

theorem freshLabel_kernelJoin (W : Hypergraphon (r + 3) Ω) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (b w : ℝ) (hb : 0 ≤ b) (hw : 0 < w)
    (hmass : b + (q : ℝ) * w = 1) (hq : r + 3 ≤ q)
    (A : KGraph (r + 3) (FreshVertex q U))
    (x : SampleSpace (r + 3) (FreshVertex q U) (KernelJoinVertex q Ω)) (u : U) :
    freshLabel ((W.kernelJoin q).sampleThresholdBits (kernelJoinMeasure μ q b w) A
      (freshEndpoints q) ((((q - 2).descFactorial (r + 1) : ℝ) * w ^ (r + 1)) / 2) x) u =
      firstLow (fun i => SameRoot (x.1.1 (Sum.inl (Sum.inl i))).2 (x.1.1 (Sum.inr u)).2) := by
  apply firstLow_congr
  intro i
  constructor
  · intro h
    exact (W.kernelJoin_conditionalPairDensity_lt_half_iff μ b w hb hw hmass hq _ _ _).mp
      (of_decide_eq_true h)
  · intro h
    exact decide_eq_true
      ((W.kernelJoin_conditionalPairDensity_lt_half_iff μ b w hb hw hmass hq _ _ _).mpr h)

theorem freshLabel_kernelJoin_of_rootLabels (W : Hypergraphon (r + 3) Ω) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (b w : ℝ) (hb : 0 ≤ b) (hw : 0 < w)
    (hmass : b + (q : ℝ) * w = 1) (hq : r + 3 ≤ q)
    (A : KGraph (r + 3) (FreshVertex q U))
    (x : SampleSpace (r + 3) (FreshVertex q U) (KernelJoinVertex q Ω))
    (perm : Equiv.Perm (Fin q))
    (ha : ∀ i, (x.1.1 (Sum.inl (Sum.inl i))).2 = Sum.inr (perm i)) (u : U) :
    freshLabel ((W.kernelJoin q).sampleThresholdBits (kernelJoinMeasure μ q b w) A
      (freshEndpoints q) ((((q - 2).descFactorial (r + 1) : ℝ) * w ^ (r + 1)) / 2) x) u =
        permutedRootLabel perm (x.1.1 (Sum.inr u)).2 := by
  rw [freshLabel_kernelJoin W μ b w hb hw hmass hq]
  simp_rw [ha]
  cases hl : (x.1.1 (Sum.inr u)).2 with
  | inl z => cases z; exact firstLow_sameRoot_data perm
  | inr c => exact firstLow_sameRoot_root perm c

theorem fresh_data_of_kernelJoin_witness (W : Hypergraphon (r + 3) Ω) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (b w : ℝ) (hb : 0 ≤ b) (hw : 0 < w)
    (hmass : b + (q : ℝ) * w = 1) (hq : r + 3 ≤ q)
    (A : KGraph (r + 3) (FreshVertex q U))
    (x : SampleSpace (r + 3) (FreshVertex q U) (KernelJoinVertex q Ω))
    (hwit : freshWitness ((W.kernelJoin q).sampleThresholdBits (kernelJoinMeasure μ q b w) A
      (freshEndpoints q) ((((q - 2).descFactorial (r + 1) : ℝ) * w ^ (r + 1)) / 2) x))
    (hd : ∀ u, freshLabel ((W.kernelJoin q).sampleThresholdBits (kernelJoinMeasure μ q b w) A
      (freshEndpoints q) ((((q - 2).descFactorial (r + 1) : ℝ) * w ^ (r + 1)) / 2) x) u = none) :
    ∀ u, (x.1.1 (Sum.inr u)).2 = Sum.inl () := by
  obtain ⟨perm, ha, _hu⟩ := (labelWitness_iff _ _).mp
    ((freshWitness_kernelJoin W μ b w hb hw hmass hq A x).mp hwit)
  intro u
  have h := hd u
  rw [freshLabel_kernelJoin_of_rootLabels W μ b w hb hw hmass hq A x perm ha u] at h
  exact (permutedRootLabel_eq_none perm _).mp h

end SingletonTransfer.Structure.AnchorWitnessSampling
