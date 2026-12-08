module

public import SingletonTransfer.Structure.AnchorRootLimit
public import SingletonTransfer.Structure.AnchorCrossLimit

/-!
# Actual finite recovery along a sequence converging to a canonical join

All three expected loss terms have been derived from actual finite local
tests.  The positive witness probability permits a real finite choice of
anchors at each order.  Its genuine partition has total recovery loss tending
to zero, ready for the homomorphism-removal cleanup.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.KGraph

open scoped BigOperators
attribute [local instance] Classical.propDecidable

universe u v
variable {k q N : ℕ} {A : Type u} [Fintype A] {C : A → Type v}
  [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]

theorem anchorWeightedLoss_add (G : KGraph k (Fin N)) (θ : ℝ)
    (L M : (Fin q → Fin N) → ℝ) :
    anchorWeightedLoss G θ (fun a => L a + M a) =
      anchorWeightedLoss G θ L + anchorWeightedLoss G θ M := by
  simp only [anchorWeightedLoss, Finset.sum_add_distrib, add_div]

theorem anchorWeightedLoss_sum (G : KGraph k (Fin N)) (θ : ℝ)
    (L : A → (Fin q → Fin N) → ℝ) :
    anchorWeightedLoss G θ (fun a => ∑ i, L i a) = ∑ i, anchorWeightedLoss G θ (L i) := by
  unfold anchorWeightedLoss
  rw [Finset.sum_comm, Finset.sum_div]

theorem anchorWeightedLoss_recovery (Q : ∀ i, KGraph k (C i)) (G : KGraph k (Fin N)) (θ w : ℝ) :
    anchorWeightedLoss G θ (anchorRecoveryLoss (q := q) Q G θ w) =
      (∑ i : Fin q, anchorWeightedLoss G θ (fun a : Fin q → Fin N =>
        (((anchorRootSet G θ a i).card : ℝ) / N - w) ^ 2)) +
      anchorWeightedLoss G θ (fun a : Fin q → Fin N =>
        labeledEditDistance G (partitionJoin (anchorLabel G θ a) G)) +
      ∑ i, anchorWeightedLoss G θ (fun a : Fin q → Fin N => dataHomMass (Q i) G (anchorLabel G θ a)) := by
  unfold anchorRecoveryLoss partitionRecoveryLoss partitionRootLoss
  rw [anchorWeightedLoss_add, anchorWeightedLoss_add, anchorWeightedLoss_sum, anchorWeightedLoss_sum]
  simp only [Fintype.card_fin, anchorRootSet]

/-- The actual label of the chosen finite witness; arbitrary initial zero-probability
orders receive the all-data label. -/
def selectedRecoveryLabel (Q : ∀ i, KGraph k (C i)) (G : KGraph k (Fin N)) (θ w : ℝ) :
    Fin N → Option (Fin q) := selectedAnchorLabel G θ (anchorRecoveryLoss Q G θ w)

theorem partitionRecoveryLoss_selected (Q : ∀ i, KGraph k (C i)) (G : KGraph k (Fin N)) (θ w : ℝ)
    (hp : 0 < anchorWitnessProbability (q := q) G θ) :
    partitionRecoveryLoss Q G w (selectedRecoveryLabel (q := q) Q G θ w) =
      selectedAnchorLoss G θ (anchorRecoveryLoss (q := q) Q G θ w) := by
  obtain ⟨a, u, hs, _hw, _hL⟩ := selectedAnchors_good G θ (anchorRecoveryLoss (q := q) Q G θ w) hp
  have hl : selectedRecoveryLabel Q G θ w = anchorLabel G θ a := by
    funext x
    simp only [selectedRecoveryLabel, selectedAnchorLabel, hs, Option.elim_some]
  rw [hl]
  simp only [selectedAnchorLoss, hs, Option.elim_some, anchorRecoveryLoss]

end SingletonTransfer.KGraph

namespace SingletonTransfer.Structure.AnchorWitnessSampling

open KGraph Hypergraphon MeasureTheory Filter
open scoped BigOperators Topology unitInterval

universe u v w
variable {r q : ℕ} {A : Type u} [Fintype A] {C : A → Type v}
  [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]
variable {Ω : Type w} [MeasurableSpace Ω]

abbrev recoveryThreshold (r q : ℕ) (w : ℝ) : ℝ :=
  (((q - 2).descFactorial (r + 1) : ℝ) * w ^ (r + 1)) / 2

theorem tendsto_anchorWeightedRecoveryLoss (W : Hypergraphon (r + 3) Ω)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (b w : ℝ) (hb : 0 ≤ b) (hw : 0 < w)
    (hmass : b + (q : ℝ) * w = 1) (hq : r + 3 ≤ q)
    (Q : ∀ i, KGraph (r + 3) (C i)) (hQ : ∀ i, W.homDensity μ (Q i) = 0)
    (N : ℕ → ℕ) (G : (j : ℕ) → KGraph (r + 3) (Fin (N j)))
    (hN : Tendsto N atTop atTop)
    (hG : ∀ B : FiniteGraph (r + 3), Tendsto (fun j => finiteHomDensity B (G j)) atTop
      (nhds ((W.kernelJoin q).homDensity (kernelJoinMeasure μ q b w) B.2))) :
    Tendsto (fun j => anchorWeightedLoss (G j) (recoveryThreshold r q w)
      (anchorRecoveryLoss (q := q) Q (G j) (recoveryThreshold r q w) w)) atTop (nhds 0) := by
  have hr := tendsto_finsetSum (s := Finset.univ) (fun i _ =>
    tendsto_anchorWeightedRootError W μ b w hb hw hmass hq N G hN hG i)
  have he := tendsto_anchorWeightedEdit W μ b w hb hw hmass hq N G hN hG
  have hd := tendsto_finsetSum (s := Finset.univ) (fun i _ =>
    tendsto_anchorWeightedDataHomMass W μ b w hb hw hmass hq N G hN hG (Q i) (hQ i))
  simpa only [anchorWeightedLoss_recovery, Finset.sum_const_zero, add_zero]
    using (hr.add he).add hd

/-- The concrete finite choices have genuine total recovery loss tending to zero. -/
theorem tendsto_selectedRecoveryLoss (W : Hypergraphon (r + 3) Ω)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (b w : ℝ) (hb : 0 ≤ b) (hw : 0 < w)
    (hmass : b + (q : ℝ) * w = 1) (hq : r + 3 ≤ q)
    (Q : ∀ i, KGraph (r + 3) (C i)) (hQ : ∀ i, W.homDensity μ (Q i) = 0)
    (N : ℕ → ℕ) (G : (j : ℕ) → KGraph (r + 3) (Fin (N j)))
    (hN : Tendsto N atTop atTop)
    (hG : ∀ B : FiniteGraph (r + 3), Tendsto (fun j => finiteHomDensity B (G j)) atTop
      (nhds ((W.kernelJoin q).homDensity (kernelJoinMeasure μ q b w) B.2))) :
    Tendsto (fun j => partitionRecoveryLoss Q (G j) w
      (selectedRecoveryLabel (q := q) Q (G j) (recoveryThreshold r q w) w)) atTop (nhds 0) := by
  have hp := anchorWitness_limit_pos (q := q) hw
  have hprob := tendsto_anchorWitnessProbability W μ b w hb hw hmass hq N G hN hG
  have hweighted := tendsto_anchorWeightedRecoveryLoss W μ b w hb hw hmass hq Q hQ N G hN hG
  have hselected := tendsto_selectedAnchorLoss G (recoveryThreshold r q w)
    (fun j => anchorRecoveryLoss Q (G j) (recoveryThreshold r q w) w)
    (fun j a => partitionRecoveryLoss_nonneg Q (G j) w _) hp hprob hweighted
  apply hselected.congr'
  filter_upwards [hprob.eventually (lt_mem_nhds hp)] with j hj
  exact (partitionRecoveryLoss_selected Q (G j) (recoveryThreshold r q w) w hj).symm

/-- The partition required before removal in Proposition 4.2 exists along every
sequence converging to a genuine canonical join with zero forbidden-image densities. -/
theorem exists_anchorPartition_vanishingLoss (W : Hypergraphon (r + 3) Ω)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (b w : ℝ) (hb : 0 ≤ b) (hw : 0 < w)
    (hmass : b + (q : ℝ) * w = 1) (hq : r + 3 ≤ q)
    (Q : ∀ i, KGraph (r + 3) (C i)) (hQ : ∀ i, W.homDensity μ (Q i) = 0)
    (N : ℕ → ℕ) (G : (j : ℕ) → KGraph (r + 3) (Fin (N j)))
    (hN : Tendsto N atTop atTop)
    (hG : ∀ B : FiniteGraph (r + 3), Tendsto (fun j => finiteHomDensity B (G j)) atTop
      (nhds ((W.kernelJoin q).homDensity (kernelJoinMeasure μ q b w) B.2))) :
    ∃ label : (j : ℕ) → Fin (N j) → Option (Fin q),
      Tendsto (fun j => partitionRecoveryLoss Q (G j) w (label j)) atTop (nhds 0) :=
  ⟨fun j => selectedRecoveryLabel Q (G j) (recoveryThreshold r q w) w,
    tendsto_selectedRecoveryLoss W μ b w hb hw hmass hq Q hQ N G hN hG⟩

end SingletonTransfer.Structure.AnchorWitnessSampling
