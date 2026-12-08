module

public import SingletonTransfer.Structure.AnchorWitnessLimit

/-!
# Exact finite-label evaluation of pair-only tests in the genuine join

The conditional-pair gap removes all dependence on latent vertex and face
coordinates.  What remains is the actual finite independent root/data label
law, with its explicit product weights.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.Hypergraphon

open MeasureTheory Filter
open scoped BigOperators Topology unitInterval
attribute [local instance] Classical.propDecidable

universe u v w
variable {r q : ℕ} {V : Type u} {T : Type v}
  [Fintype V] [DecidableEq V] [Fintype T] [DecidableEq T]
variable {Ω : Type w} [MeasurableSpace Ω]

def emptyJoinLabelBits (endpoints : T → MomentAttachment.Pair V)
    (l : V → JoinLabel q) : (KGraph.empty (r + 3) V).edges ⊕ T → Bool
  | Sum.inl e => False.elim (by simpa only [KGraph.empty, Finset.notMem_empty] using e.property)
  | Sum.inr i => decide (AnchorWitnessSampling.SameRoot (l (endpoints i).val.1)
      (l (endpoints i).val.2))

omit [Fintype V] [Fintype T] [DecidableEq T] in
theorem sampleThresholdBits_kernelJoin_empty (W : Hypergraphon (r + 3) Ω)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (b w : ℝ) (hb : 0 ≤ b) (hw : 0 < w)
    (hmass : b + (q : ℝ) * w = 1) (hq : r + 3 ≤ q)
    (endpoints : T → MomentAttachment.Pair V)
    (x : SampleSpace (r + 3) V (KernelJoinVertex q Ω)) :
    (W.kernelJoin q).sampleThresholdBits (kernelJoinMeasure μ q b w)
      (KGraph.empty (r + 3) V) endpoints
      ((((q - 2).descFactorial (r + 1) : ℝ) * w ^ (r + 1)) / 2) x =
        emptyJoinLabelBits endpoints (fun v => (x.1.1 v).2) := by
  funext i
  cases i with
  | inl e => exact False.elim (by simpa only [KGraph.empty, Finset.notMem_empty] using e.property)
  | inr i =>
      change decide _ = decide _
      congr 1
      exact propext (W.kernelJoin_conditionalPairDensity_lt_half_iff μ b w hb hw hmass hq _ _ _)

omit [Fintype T] [DecidableEq T] in
/-- Every pair-only local truth table has its exact finite-label expectation. -/
theorem sampleLocalTest_kernelJoin_empty (W : Hypergraphon (r + 3) Ω)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (b w : ℝ) (hb : 0 ≤ b) (hw : 0 < w)
    (hmass : b + (q : ℝ) * w = 1) (hq : r + 3 ≤ q)
    (endpoints : T → MomentAttachment.Pair V)
    (test : ((KGraph.empty (r + 3) V).edges ⊕ T → Bool) → ℝ) :
    (W.kernelJoin q).sampleLocalTest (kernelJoinMeasure μ q b w)
      (KGraph.empty (r + 3) V) endpoints
      ((((q - 2).descFactorial (r + 1) : ℝ) * w ^ (r + 1)) / 2) test =
      ∑ l : V → JoinLabel q, (∏ v, kernelJoinLabelWeight q b w (l v)) *
        test (emptyJoinLabelBits endpoints l) := by
  let := kernelJoinLabelMeasure_probability (q := q) b w hb hw.le hmass
  let F : (V → JoinLabel q) → ℝ := fun l => test (emptyJoinLabelBits endpoints l)
  let f : Coordinates (r + 3) V (KernelJoinVertex q Ω) → ℝ := fun x => F (fun v => (x.1 v).2)
  have hf : Integrable f (coordinateMeasure (kernelJoinMeasure μ q b w)) := by
    apply Integrable.of_bound
      ((measurable_of_finite F).comp (show Measurable
        (fun x : Coordinates (r + 3) V (KernelJoinVertex q Ω) => fun v => (x.1 v).2) from by fun_prop)).aestronglyMeasurable
      (∑ l : V → JoinLabel q, ‖F l‖)
    exact ae_of_all _ (fun x => Finset.single_le_sum (fun l _ => norm_nonneg (F l))
      (Finset.mem_univ (fun v => (x.1 v).2)))
  calc
    _ = ∫ x, f x.1 ∂sampleMeasure (kernelJoinMeasure μ q b w) := by
      apply integral_congr_ae
      exact ae_of_all _ (fun x => congrArg test
        (W.sampleThresholdBits_kernelJoin_empty μ b w hb hw hmass hq endpoints x))
    _ = ∫ x, f x ∂coordinateMeasure (kernelJoinMeasure μ q b w) := by
      rw [sampleMeasure, integral_fun_fst]
      simp
    _ = _ := by
      rw [integral_kernelJoin_split μ b w hb hw.le f hf]
      apply Finset.sum_congr rfl
      intro l _
      congr 1
      change (∫ _x : Coordinates (r + 3) V Ω, F l ∂coordinateMeasure μ) = F l
      simp

theorem tendsto_finiteLocalTest_kernelJoin (W : Hypergraphon (r + 3) Ω)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (b w : ℝ) (hb : 0 ≤ b) (hw : 0 < w)
    (hmass : b + (q : ℝ) * w = 1) (hq : r + 3 ≤ q)
    (A : KGraph (r + 3) V) (endpoints : T → MomentAttachment.Pair V)
    (N : ℕ → ℕ) (G : (j : ℕ) → KGraph (r + 3) (Fin (N j)))
    (hN : Tendsto N atTop atTop)
    (hG : ∀ B : FiniteGraph (r + 3), Tendsto (fun j => finiteHomDensity B (G j)) atTop
      (nhds ((W.kernelJoin q).homDensity (kernelJoinMeasure μ q b w) B.2)))
    (test : (A.edges ⊕ T → Bool) → ℝ) :
    Tendsto (fun j => finiteLocalTest A endpoints (G j)
      ((((q - 2).descFactorial (r + 1) : ℝ) * w ^ (r + 1)) / 2) test) atTop
      (nhds ((W.kernelJoin q).sampleLocalTest (kernelJoinMeasure μ q b w) A endpoints
        ((((q - 2).descFactorial (r + 1) : ℝ) * w ^ (r + 1)) / 2) test)) := by
  let := kernelJoinLabelMeasure_probability (q := q) b w hb hw.le hmass
  exact (W.kernelJoin q).tendsto_finiteLocalTest (kernelJoinMeasure μ q b w)
    A endpoints N G hN hG (kernelJoin_pairGap_pos hq hw)
    (ae_of_all _ (fun x i =>
      W.kernelJoin_conditionalPairDensity_zero_or_ge μ b w hb hw.le hmass _ _ _)) test

end SingletonTransfer.Structure.Hypergraphon
