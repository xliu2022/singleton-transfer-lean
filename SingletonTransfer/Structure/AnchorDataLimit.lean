module

public import SingletonTransfer.Structure.AnchorDataTests
public import SingletonTransfer.Structure.KernelAnchorLabels
public import SingletonTransfer.Structure.JoinDataSampling

/-!
# Vanishing expected forbidden counts in the recovered data part

On every anchor witness, a tested vertex assigned to data is in the actual
kernel data region.  The test is therefore dominated by the genuine all-data
homomorphism event.  Its integral is `b^v(Q) t(Q,W)`, hence zero for forbidden
homomorphic images.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.AnchorWitnessSampling

open KGraph Hypergraphon MeasureTheory Filter
open scoped BigOperators Topology unitInterval
attribute [local instance] Classical.propDecidable

universe u v
variable {r q : ℕ} {U : Type u} [Fintype U] [DecidableEq U]
variable {Ω : Type v} [MeasurableSpace Ω]

def freshEmbedding (q : ℕ) : U ↪ FreshVertex q U := ⟨Sum.inr, Sum.inr_injective⟩

theorem dataTest_nonneg (Q : KGraph (r + 3) U)
    (bits : (freshGraph (q := q) Q).edges ⊕ FreshPairIndex q U → Bool) : 0 ≤ dataTest Q bits := by
  unfold dataTest
  split <;> norm_num

theorem dataTest_sample_le (W : Hypergraphon (r + 3) Ω) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (b w : ℝ) (hb : 0 ≤ b) (hw : 0 < w)
    (hmass : b + (q : ℝ) * w = 1) (hq : r + 3 ≤ q) (Q : KGraph (r + 3) U)
    (x : SampleSpace (r + 3) (FreshVertex q U) (KernelJoinVertex q Ω)) :
    dataTest Q ((W.kernelJoin q).sampleThresholdBits (kernelJoinMeasure μ q b w)
      (freshGraph Q) (freshEndpoints q)
      ((((q - 2).descFactorial (r + 1) : ℝ) * w ^ (r + 1)) / 2) x) ≤
        W.kernelJoinDataHomIndicator Q (freshEmbedding q) x := by
  unfold dataTest
  split
  next h =>
    rcases h with ⟨hwit, hd, he⟩
    have hdata := fresh_data_of_kernelJoin_witness W μ b w hb hw hmass hq (freshGraph Q) x hwit hd
    have hhom : (W.kernelJoin q).homMapIndicator Q (freshEmbedding q) x = 1 := by
      apply Finset.prod_eq_one
      intro e _
      exact of_decide_eq_true (he e)
    change (1 : ℝ) ≤ if ∀ u, (x.1.1 (Sum.inr u)).2 = Sum.inl () then
      (W.kernelJoin q).homMapIndicator Q (freshEmbedding q) x else 0
    rw [ite_eq_left hdata, hhom]
  next _ => exact (W.kernelJoinDataHomIndicator_range Q (freshEmbedding q) x).1

theorem sampleLocalTest_kernelJoin_data (W : Hypergraphon (r + 3) Ω)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (b w : ℝ) (hb : 0 ≤ b) (hw : 0 < w)
    (hmass : b + (q : ℝ) * w = 1) (hq : r + 3 ≤ q) (Q : KGraph (r + 3) U)
    (hQ : W.homDensity μ Q = 0) :
    (W.kernelJoin q).sampleLocalTest (kernelJoinMeasure μ q b w)
      (freshGraph Q) (freshEndpoints q)
      ((((q - 2).descFactorial (r + 1) : ℝ) * w ^ (r + 1)) / 2) (dataTest Q) = 0 := by
  let := kernelJoinLabelMeasure_probability (q := q) b w hb hw.le hmass
  have hle := integral_mono
    ((W.kernelJoin q).integrable_sampleLocalTest (kernelJoinMeasure μ q b w)
      (freshGraph Q) (freshEndpoints q) _ (dataTest Q))
    (W.integrable_kernelJoinDataHomIndicator Q (freshEmbedding q) μ b w hb hw.le hmass)
    (fun x => dataTest_sample_le W μ b w hb hw hmass hq Q x)
  rw [W.integral_kernelJoinDataHomIndicator Q (freshEmbedding q) μ b w hb hw.le hmass,
    hQ, mul_zero] at hle
  exact le_antisymm hle (integral_nonneg (fun x => dataTest_nonneg Q _))

/-- The actual witness-weighted ambient count of every zero-density data test vanishes. -/
theorem tendsto_anchorWeightedDataHomMass (W : Hypergraphon (r + 3) Ω)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (b w : ℝ) (hb : 0 ≤ b) (hw : 0 < w)
    (hmass : b + (q : ℝ) * w = 1) (hq : r + 3 ≤ q)
    (N : ℕ → ℕ) (G : (j : ℕ) → KGraph (r + 3) (Fin (N j)))
    (hN : Tendsto N atTop atTop)
    (hG : ∀ B : FiniteGraph (r + 3), Tendsto (fun j => finiteHomDensity B (G j)) atTop
      (nhds ((W.kernelJoin q).homDensity (kernelJoinMeasure μ q b w) B.2)))
    (Q : KGraph (r + 3) U) (hQ : W.homDensity μ Q = 0) :
    Tendsto (fun j => anchorWeightedLoss (G j)
      ((((q - 2).descFactorial (r + 1) : ℝ) * w ^ (r + 1)) / 2)
      (fun a : Fin q → Fin (N j) => dataHomMass Q (G j)
        (anchorLabel (G j) ((((q - 2).descFactorial (r + 1) : ℝ) * w ^ (r + 1)) / 2) a)))
      atTop (nhds 0) := by
  have ht := W.tendsto_finiteLocalTest_kernelJoin μ b w hb hw hmass hq
    (freshGraph Q) (freshEndpoints q) N G hN hG (dataTest Q)
  rw [sampleLocalTest_kernelJoin_data W μ b w hb hw hmass hq Q hQ] at ht
  apply ht.congr'
  exact Eventually.of_forall (fun j => finiteLocalTest_data Q (G j) _)

end SingletonTransfer.Structure.AnchorWitnessSampling
