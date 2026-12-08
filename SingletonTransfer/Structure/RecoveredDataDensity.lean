module

public import SingletonTransfer.Structure.RecoveredJoin
public import SingletonTransfer.Structure.JoinDensityLimits
public import SingletonTransfer.Structure.OptimalMasses

/-! # The recovered data graph has the original extremal density -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.KGraph

open Filter Palette
open scoped Topology
attribute [local instance] Classical.propDecidable

universe u v
variable {k q : ℕ} {ι : Type u} {C : ι → Type v}
  [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]

theorem tendsto_uniformValue_of_labeledEditDistance
    {N : ℕ → ℕ} (G J : (j : ℕ) → KGraph k (Fin (N j)))
    {a : ℝ} (hp : Tendsto (fun j => (G j).uniformValue) atTop (nhds a))
    (hd : Tendsto (fun j => labeledEditDistance (G j) (J j)) atTop (nhds 0)) :
    Tendsto (fun j => (J j).uniformValue) atTop (nhds a) := by
  have ha : Tendsto (fun j => |(G j).uniformValue - (J j).uniformValue|)
      atTop (nhds 0) :=
    squeeze_zero (fun _ => abs_nonneg _)
      (fun j => abs_uniformValue_sub_le_labeled (G j) (J j)) hd
  have hs : Tendsto (fun j => (G j).uniformValue - (J j).uniformValue)
      atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [Real.norm_eq_abs] using ha
  simpa only [sub_sub_cancel, sub_zero] using hp.sub hs

omit [∀ i, DecidableEq (C i)] in
theorem tendsto_uniformValue_recoveredData
    (F : ∀ i, KGraph k (C i)) (hk : 3 ≤ k)
    (hF : ∀ i, (F i).edges.Nonempty) {h : ℕ}
    (hsize : ∀ i, Fintype.card (C i) ≤ h)
    {N : ℕ → ℕ} (G : (j : ℕ) → KGraph k (Fin (N j))) (w : ℝ)
    (label : (j : ℕ) → Fin (N j) → Option (Fin q))
    (hN : Tendsto N atTop atTop) (hb : 0 < 1 - (q : ℝ) * w)
    (hL : Tendsto (fun j => partitionRecoveryLoss (homImageFamily F h) (G j) w (label j))
      atTop (nhds 0))
    {a β : ℝ} (hp : Tendsto (fun j => (G j).uniformValue) atTop (nhds β))
    (hβ : β = rootPolynomial q k (1 - (q : ℝ) * w) (fun _ => w) -
      (1 - (q : ℝ) * w) ^ k + (1 - (q : ℝ) * w) ^ k * a) :
    Tendsto (fun j => (recoveredData F hF (G j) (label j)).uniformValue) atTop (nhds a) := by
  let D : ℕ → Type := fun j => ↥(labelFiber (label j) none)
  let R : ℕ → Fin q → Type := fun j i => ↥(labelFiber (label j) (some i))
  let B := fun j => recoveredData F hF (G j) (label j)
  have hcard (j : ℕ) : Fintype.card (JoinVertex (D j) (R j)) = N j := by
    exact (Fintype.card_congr (partitionVertexEquiv (label j))).trans (Fintype.card_fin _)
  have hN' : Tendsto (fun j => Fintype.card (JoinVertex (D j) (R j))) atTop atTop := by
    simpa only [hcard] using hN
  have hd : Tendsto (fun j => (Fintype.card (D j) : ℝ) /
      Fintype.card (JoinVertex (D j) (R j))) atTop (nhds (1 - (q : ℝ) * w)) := by
    simpa only [hcard, D, Fintype.card_coe] using
      tendsto_dataFraction_of_recoveryLoss (homImageFamily F h) G w label hN hL
  have hr (i : Fin q) : Tendsto (fun j => (Fintype.card (R j i) : ℝ) /
      Fintype.card (JoinVertex (D j) (R j))) atTop (nhds w) := by
    simpa only [hcard, R, Fintype.card_coe] using
      tendsto_rootFraction_of_recoveryLoss (homImageFamily F h) G w label hL i
  have hj := tendsto_uniformValue_of_labeledEditDistance G
    (fun j => recoveredJoin F hF (G j) (label j)) hp
    (tendsto_labeledEditDistance_recoveredJoin F hk hF hsize G w label hN hb hL)
  have hj' : Tendsto (fun j => (canonicalJoin (B j) (R j)).uniformValue) atTop (nhds β) := by
    apply hj.congr
    intro j
    change (partitionJoinOn (label j) (B j)).uniformValue = _
    rw [← canonicalJoin_partitionVertexEquiv, uniformValue_relabel_equiv]
  exact tendsto_uniformValue_data_of_canonicalJoin (fun j => D j) (fun j i => R j i)
    B hN' hb hd hr hj' hβ

end SingletonTransfer.KGraph

namespace SingletonTransfer.Structure
open KGraph Palette Filter
open scoped Topology

variable {k q : ℕ}

theorem OptimalJoinMasses.phi_eq_rootPolynomial {a : ℝ}
    (M : OptimalJoinMasses q k a) (hq : 0 < q) :
    phi q k a = rootPolynomial q k M.dataMass (fun _ => M.rootMass) -
      M.dataMass ^ k + M.dataMass ^ k * a := by
  have hqne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq)
  have hr : M.rootMass = (1 - M.dataMass) / q := by
    apply (eq_div_iff hqne).mpr
    linarith only [M.sum_one]
  have hpoly := rootPolynomial_uniform q k (1 - M.dataMass)
  simp only [sub_sub_cancel] at hpoly
  rw [hr, hpoly]
  have h := M.maximizes
  unfold phiObjective at h
  simp only [sub_sub_cancel] at h ⊢
  nlinarith only [h]

universe u v
variable {ι : Type u} {C : ι → Type v}
  [Fintype ι] [Nonempty ι] [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]

/-- Once the actual finite partition loss is small, its genuine hom-free
data cores have the original Turán density, for the exact forbidden graph. -/
theorem recoveredData_extremal_density
    (F : ∀ i, KGraph k (C i)) (hk : 3 ≤ k)
    (hF : ∀ i, (F i).edges.Nonempty) (hq : forbiddenThreshold k C ≤ q)
    (M : OptimalJoinMasses q k (OrdinaryDensity.density F)) {h : ℕ}
    (hsize : ∀ i, Fintype.card (C i) ≤ h)
    {N : ℕ → ℕ} (G : (j : ℕ) → KGraph k (Fin (N j)))
    (hG : NearExtremal (fun _ : Unit => forbiddenGraph F hF hk q hq) N G)
    (label : (j : ℕ) → Fin (N j) → Option (Fin q))
    (hL : Tendsto (fun j => partitionRecoveryLoss (homImageFamily F h)
      (G j) M.rootMass (label j)) atTop (nhds 0)) :
    Tendsto (fun j => (recoveredData F hF (G j) (label j)).uniformValue)
      atTop (nhds (OrdinaryDensity.density F)) := by
  have hnum := proposition_2_3.{u, v, 0} F hF hk q hq
  have hqpos : 0 < q := by have := hnum.1; omega
  have hb : 1 - (q : ℝ) * M.rootMass = M.dataMass := by linarith only [M.sum_one]
  apply tendsto_uniformValue_recoveredData F hk hF hsize G M.rootMass label hG.1
    (by rw [hb]; exact M.data_pos) hL hG.2.2
  rw [hnum.2.2.2.2.2.1, hb]
  exact M.phi_eq_rootPolynomial hqpos

end SingletonTransfer.Structure
