module

public import SingletonTransfer.Structure.AnchorRootTests
public import SingletonTransfer.Structure.AnchorLabelMoments

/-!
# Vanishing expected root-size loss

The limiting root labels of two fresh vertices are independent.  Given an
actual anchor witness, both centered indicators have mean zero, so the exact
finite two-vertex test has limiting expectation zero.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.AnchorWitnessSampling

open KGraph Hypergraphon MeasureTheory Filter
open scoped BigOperators Topology unitInterval
attribute [local instance] Classical.propDecidable

universe u
variable {r q : ℕ} {Ω : Type u} [MeasurableSpace Ω]

theorem sum_rootSizeTest_label_weights (b w : ℝ) (hmass : b + (q : ℝ) * w = 1) (i : Fin q) :
    (∑ l : FreshVertex q (Fin 2) → JoinLabel q,
      (∏ v, kernelJoinLabelWeight q b w (l v)) *
        rootSizeTest r q i w (emptyJoinLabelBits (freshEndpoints q) l)) = 0 := by
  rw [sum_weighted_sumLabels]
  apply Finset.sum_eq_zero
  intro a _
  by_cases ha : LabelWitness (fun j => a (Sum.inl j)) (fun j => a (Sum.inr j))
  · obtain ⟨perm, hp, _hu⟩ := (labelWitness_iff _ _).mp ha
    have hs : (∑ z : Fin 2 → JoinLabel q, (∏ v, kernelJoinLabelWeight q b w (z v)) *
        rootSizeTest r q i w (emptyJoinLabelBits (freshEndpoints q) (Sum.elim a z))) = 0 := by
      convert sum_weighted_centered_rootPair b w hmass (perm i) using 1
      apply Finset.sum_congr rfl
      intro z _
      congr 1
      have hwit : freshWitness (emptyJoinLabelBits (r := r) (freshEndpoints q) (Sum.elim a z)) :=
        (freshWitness_labelBits (r := r) (Sum.elim a z)).mpr ha
      rw [rootSizeTest, ite_eq_left hwit]
      rw [freshLabel_labelBits_of_rootLabels _ perm hp 0,
        freshLabel_labelBits_of_rootLabels _ perm hp 1]
      simp only [permutedRootLabel_eq_some, Sum.elim_inr]
    rw [hs, mul_zero]
  · have hs : (∑ z : Fin 2 → JoinLabel q, (∏ v, kernelJoinLabelWeight q b w (z v)) *
        rootSizeTest r q i w (emptyJoinLabelBits (freshEndpoints q) (Sum.elim a z))) = 0 := by
      apply Finset.sum_eq_zero
      intro z _
      have hn : ¬freshWitness (emptyJoinLabelBits (r := r) (freshEndpoints q) (Sum.elim a z)) :=
        fun h => ha ((freshWitness_labelBits (r := r) (Sum.elim a z)).mp h)
      simp only [rootSizeTest, ite_eq_right hn, mul_zero]
    rw [hs, mul_zero]

theorem sampleLocalTest_kernelJoin_rootSize (W : Hypergraphon (r + 3) Ω)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (b w : ℝ) (hb : 0 ≤ b) (hw : 0 < w)
    (hmass : b + (q : ℝ) * w = 1) (hq : r + 3 ≤ q) (i : Fin q) :
    (W.kernelJoin q).sampleLocalTest (kernelJoinMeasure μ q b w)
      (KGraph.empty (r + 3) (FreshVertex q (Fin 2))) (freshEndpoints q)
      ((((q - 2).descFactorial (r + 1) : ℝ) * w ^ (r + 1)) / 2) (rootSizeTest r q i w) = 0 := by
  rw [W.sampleLocalTest_kernelJoin_empty μ b w hb hw hmass hq]
  exact sum_rootSizeTest_label_weights b w hmass i

/-- The actual witness-weighted square of each recovered root-size error vanishes. -/
theorem tendsto_anchorWeightedRootError (W : Hypergraphon (r + 3) Ω)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (b w : ℝ) (hb : 0 ≤ b) (hw : 0 < w)
    (hmass : b + (q : ℝ) * w = 1) (hq : r + 3 ≤ q)
    (N : ℕ → ℕ) (G : (j : ℕ) → KGraph (r + 3) (Fin (N j)))
    (hN : Tendsto N atTop atTop)
    (hG : ∀ B : FiniteGraph (r + 3), Tendsto (fun j => finiteHomDensity B (G j)) atTop
      (nhds ((W.kernelJoin q).homDensity (kernelJoinMeasure μ q b w) B.2))) (i : Fin q) :
    Tendsto (fun j => anchorWeightedLoss (G j)
      ((((q - 2).descFactorial (r + 1) : ℝ) * w ^ (r + 1)) / 2)
      (fun a : Fin q → Fin (N j) =>
        (((anchorRootSet (G j) ((((q - 2).descFactorial (r + 1) : ℝ) * w ^ (r + 1)) / 2) a i).card : ℝ) /
          N j - w) ^ 2)) atTop (nhds 0) := by
  have ht := W.tendsto_finiteLocalTest_kernelJoin μ b w hb hw hmass hq
    (KGraph.empty (r + 3) (FreshVertex q (Fin 2))) (freshEndpoints q)
    N G hN hG (rootSizeTest r q i w)
  rw [sampleLocalTest_kernelJoin_rootSize W μ b w hb hw hmass hq i] at ht
  apply ht.congr'
  filter_upwards [hN.eventually (eventually_ge_atTop 1)] with j hj
  exact finiteLocalTest_rootSize (G j) (by omega) _ w i

end SingletonTransfer.Structure.AnchorWitnessSampling
