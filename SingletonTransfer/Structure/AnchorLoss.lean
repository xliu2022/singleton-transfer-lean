module

public import SingletonTransfer.Structure.AnchorSelection
public import SingletonTransfer.Structure.AnchorDataCounts

/-!
# The genuine finite recovery loss

The three terms are the actual root-size error, the labelled edit distance
to the join on that partition, and ambient-normalized homomorphism counts
inside its data part.  Vanishing total loss gives all required component
conclusions, with no assumptions replacing any of the finite quantities.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.KGraph

open Filter
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

universe u v
variable {k q : ℕ} {V : Type u} [Fintype V] [DecidableEq V]
variable {A : Type v} [Fintype A] {C : A → Type*} [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]

def partitionRootLoss (label : V → Option (Fin q)) (w : ℝ) : ℝ :=
  ∑ i : Fin q, (((labelFiber label (some i)).card : ℝ) / Fintype.card V - w) ^ 2

def partitionRecoveryLoss (Q : ∀ i, KGraph k (C i)) (G : KGraph k V)
    (w : ℝ) (label : V → Option (Fin q)) : ℝ :=
  partitionRootLoss label w + labeledEditDistance G (partitionJoin label G) +
    ∑ i, dataHomMass (Q i) G label

def anchorRecoveryLoss (Q : ∀ i, KGraph k (C i)) (G : KGraph k V)
    (θ w : ℝ) (a : Fin q → V) : ℝ :=
  partitionRecoveryLoss Q G w (anchorLabel G θ a)

omit [DecidableEq V] [Fintype A] [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)] in
theorem partitionRootLoss_nonneg (label : V → Option (Fin q)) (w : ℝ) :
    0 ≤ partitionRootLoss label w := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem partitionRecoveryLoss_nonneg (Q : ∀ i, KGraph k (C i)) (G : KGraph k V)
    (w : ℝ) (label : V → Option (Fin q)) : 0 ≤ partitionRecoveryLoss Q G w label := by
  unfold partitionRecoveryLoss labeledEditDistance
  exact add_nonneg (add_nonneg (partitionRootLoss_nonneg label w)
    (mul_nonneg editScale_nonneg (Nat.cast_nonneg _)))
    (Finset.sum_nonneg fun i _ => dataHomMass_nonneg (Q i) G label)

theorem root_error_sq_le_partitionRecoveryLoss (Q : ∀ i, KGraph k (C i))
    (G : KGraph k V) (w : ℝ) (label : V → Option (Fin q)) (i : Fin q) :
    (((labelFiber label (some i)).card : ℝ) / Fintype.card V - w) ^ 2 ≤
      partitionRecoveryLoss Q G w label := by
  have hs := Finset.single_le_sum (s := Finset.univ)
    (f := fun j : Fin q => (((labelFiber label (some j)).card : ℝ) / Fintype.card V - w) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have he : 0 ≤ labeledEditDistance G (partitionJoin label G) :=
    mul_nonneg editScale_nonneg (Nat.cast_nonneg _)
  have hh := Finset.sum_nonneg (s := Finset.univ) (fun j _ => dataHomMass_nonneg (Q j) G label)
  unfold partitionRecoveryLoss partitionRootLoss
  linarith

theorem labeledEditDistance_le_partitionRecoveryLoss (Q : ∀ i, KGraph k (C i))
    (G : KGraph k V) (w : ℝ) (label : V → Option (Fin q)) :
    labeledEditDistance G (partitionJoin label G) ≤ partitionRecoveryLoss Q G w label := by
  have hs := partitionRootLoss_nonneg label w
  have hh := Finset.sum_nonneg (s := Finset.univ) (fun j _ => dataHomMass_nonneg (Q j) G label)
  unfold partitionRecoveryLoss
  linarith

theorem dataHomMass_le_partitionRecoveryLoss (Q : ∀ i, KGraph k (C i))
    (G : KGraph k V) (w : ℝ) (label : V → Option (Fin q)) (i : A) :
    dataHomMass (Q i) G label ≤ partitionRecoveryLoss Q G w label := by
  have hs := Finset.single_le_sum (s := Finset.univ)
    (f := fun j => dataHomMass (Q j) G label)
    (fun j _ => dataHomMass_nonneg (Q j) G label) (Finset.mem_univ i)
  have hr := partitionRootLoss_nonneg label w
  have he : 0 ≤ labeledEditDistance G (partitionJoin label G) :=
    mul_nonneg editScale_nonneg (Nat.cast_nonneg _)
  unfold partitionRecoveryLoss
  linarith

section Limits
variable {N : ℕ → ℕ} (Q : ∀ i, KGraph k (C i))
  (G : (j : ℕ) → KGraph k (Fin (N j))) (w : ℝ)
  (label : (j : ℕ) → Fin (N j) → Option (Fin q))

theorem tendsto_rootFraction_of_recoveryLoss
    (hL : Tendsto (fun j => partitionRecoveryLoss Q (G j) w (label j)) atTop (nhds 0))
    (i : Fin q) :
    Tendsto (fun j => ((labelFiber (label j) (some i)).card : ℝ) / N j) atTop (nhds w) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hh := hL.eventually (gt_mem_nhds (sq_pos_of_pos hε))
  filter_upwards [hh] with j hj
  have hs := root_error_sq_le_partitionRecoveryLoss Q (G j) w (label j) i
  simp only [Fintype.card_fin] at hs
  rw [Real.dist_eq]
  apply abs_lt.mpr
  constructor <;> nlinarith

theorem tendsto_dataFraction_of_recoveryLoss
    (hN : Tendsto N atTop atTop)
    (hL : Tendsto (fun j => partitionRecoveryLoss Q (G j) w (label j)) atTop (nhds 0)) :
    Tendsto (fun j => ((labelFiber (label j) none).card : ℝ) / N j)
      atTop (nhds (1 - (q : ℝ) * w)) := by
  have hs := tendsto_finsetSum (s := Finset.univ)
    (fun i _ => tendsto_rootFraction_of_recoveryLoss Q G w label hL i)
  have hsum : Tendsto (fun j => ∑ i : Fin q,
      ((labelFiber (label j) (some i)).card : ℝ) / N j) atTop (nhds ((q : ℝ) * w)) := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hs
  apply (tendsto_const_nhds.sub hsum).congr'
  filter_upwards [hN.eventually (eventually_ge_atTop 1)] with j hj
  have hp : (N j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hc := sum_card_labelFiber (label j)
  rw [Fintype.sum_option, Fintype.card_fin] at hc
  have hcR : ((labelFiber (label j) none).card : ℝ) +
      ∑ i : Fin q, ((labelFiber (label j) (some i)).card : ℝ) = N j := by exact_mod_cast hc
  rw [← Finset.sum_div]
  field_simp
  linarith

theorem tendsto_edit_of_recoveryLoss
    (hL : Tendsto (fun j => partitionRecoveryLoss Q (G j) w (label j)) atTop (nhds 0)) :
    Tendsto (fun j => labeledEditDistance (G j) (partitionJoin (label j) (G j)))
      atTop (nhds 0) := by
  apply squeeze_zero (fun j => mul_nonneg editScale_nonneg (Nat.cast_nonneg _))
    (fun j => labeledEditDistance_le_partitionRecoveryLoss Q (G j) w (label j)) hL

theorem tendsto_dataHomMass_of_recoveryLoss
    (hL : Tendsto (fun j => partitionRecoveryLoss Q (G j) w (label j)) atTop (nhds 0))
    (i : A) : Tendsto (fun j => dataHomMass (Q i) (G j) (label j)) atTop (nhds 0) := by
  exact squeeze_zero (fun j => dataHomMass_nonneg (Q i) (G j) (label j))
    (fun j => dataHomMass_le_partitionRecoveryLoss Q (G j) w (label j) i) hL

end Limits

end SingletonTransfer.KGraph
