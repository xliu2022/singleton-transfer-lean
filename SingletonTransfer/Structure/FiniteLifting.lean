module

public import SingletonTransfer.Structure.OptimalMasses
public import SingletonTransfer.Structure.JoinLifting
public import SingletonTransfer.Structure.JoinEditLimits
public import SingletonTransfer.Structure.CleanupMetric

/-!
# The actual construction of Proposition 4.4

The masses are selected by the proved interior maximization theorem.  The
data graph is the actual minimum-deletion hom-free core, and every root
class has the prescribed integer floor.  Thus none of the conclusions
below assumes a density formula, an optimal weight, or an edit estimate.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.KGraph

open Filter
open scoped Topology

universe u v
variable {k q : ℕ} {ι : Type u} {C : ι → Type v}
  [Fintype ι] [Nonempty ι] [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]

theorem proposition_4_4
    (F : ∀ i, KGraph k (C i)) (hF : ∀ i, (F i).edges.Nonempty) (hk : 3 ≤ k)
    (q : ℕ) (hq : Structure.forbiddenThreshold k C ≤ q)
    {n : ℕ → ℕ} {G : (j : ℕ) → KGraph k (Fin (n j))}
    (hG : NearExtremal F n G) :
    let M := Structure.optimalJoinMasses F hF hk q hq
    let B := fun j => homFreeCore F hF (G j)
    (∀ j, (B j).edges ⊆ (G j).edges ∧ HomFreeFamily F (B j)) ∧
    Tendsto (fun j => (((G j).edges \ (B j).edges).card : ℝ) / (n j : ℝ)^k)
      atTop (nhds 0) ∧
    NearExtremal F n B ∧
    NearExtremal (fun _ : Unit => Structure.forbiddenGraph F hF hk q hq)
      (fun j => roundedJoinOrder q M.rootMass M.dataMass (n j))
      (fun j => roundedJoin q M.rootMass M.dataMass (B j)) ∧
    (∀ j, |(roundedJoinOrder q M.rootMass M.dataMass (n j) : ℝ) -
      (n j : ℝ) / M.dataMass| ≤ q) := by
  dsimp only
  let M := Structure.optimalJoinMasses F hF hk q hq
  refine ⟨fun j => ⟨(homFreeCore_spec F hF (G j)).1,
      (homFreeCore_spec F hF (G j)).2.1⟩,
    tendsto_homFreeCore_deletion F hk hF n G hG.1 hG.2.1,
    hG.homFreeCore hk hF, ?_, ?_⟩
  · exact hG.roundedJoin_homFreeCore hF hk hq M.root_pos.le M.data_pos M.sum_one M.maximizes
  · intro j
    exact roundedJoinOrder_error q (n j) M.root_pos.le M.data_pos M.sum_one

/-- The cleanup followed by the actual prescribed join preserves and reflects
vanishing distance even when the original data graphs were merely free. -/
theorem proposition_4_4_edit_iff
    (F : ∀ i, KGraph k (C i)) (hF : ∀ i, (F i).edges.Nonempty) (hk : 3 ≤ k)
    (q : ℕ) (hq : Structure.forbiddenThreshold k C ≤ q)
    {n : ℕ → ℕ} (G H : (j : ℕ) → KGraph k (Fin (n j)))
    (hn : Tendsto n atTop atTop) (hG : ∀ j, FreeFamily F (G j))
    (hH : ∀ j, FreeFamily F (H j)) :
    let M := Structure.optimalJoinMasses F hF hk q hq
    Tendsto (fun j => editDistance
      (roundedJoin q M.rootMass M.dataMass (homFreeCore F hF (G j)))
      (roundedJoin q M.rootMass M.dataMass (homFreeCore F hF (H j)))) atTop (nhds 0) ↔
    Tendsto (fun j => editDistance (G j) (H j)) atTop (nhds 0) := by
  let M := Structure.optimalJoinMasses F hF hk q hq
  have hqk := (Structure.proposition_2_3.{u, v, 0} F hF hk q hq).1
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  exact (tendsto_editDistance_roundedJoin_iff (by omega) hqk M.root_pos M.data_pos
    M.sum_one hn (fun j => homFreeCore F hF (G j)) (fun j => homFreeCore F hF (H j))).trans
    (tendsto_editDistance_homFreeCore_iff F hk hF G H hn hG hH)

/-- Positive eventual separation, and hence positive lower limit, survives
the complete cleanup-and-lifting construction. -/
theorem proposition_4_4_positive_separation
    (F : ∀ i, KGraph k (C i)) (hF : ∀ i, (F i).edges.Nonempty) (hk : 3 ≤ k)
    (q : ℕ) (hq : Structure.forbiddenThreshold k C ≤ q)
    {n : ℕ → ℕ} (G H : (j : ℕ) → KGraph k (Fin (n j)))
    (hn : Tendsto n atTop atTop) (hG : ∀ j, FreeFamily F (G j))
    (hH : ∀ j, FreeFamily F (H j)) {ε : ℝ} (hε : 0 < ε)
    (hsep : ∀ᶠ j in atTop, ε ≤ editDistance (G j) (H j)) :
    let M := Structure.optimalJoinMasses F hF hk q hq
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ j in atTop, η ≤ editDistance
      (roundedJoin q M.rootMass M.dataMass (homFreeCore F hF (G j)))
      (roundedJoin q M.rootMass M.dataMass (homFreeCore F hF (H j))) := by
  let M := Structure.optimalJoinMasses F hF hk q hq
  have hqk := (Structure.proposition_2_3.{u, v, 0} F hF hk q hq).1
  have hc := eventually_lower_editDistance_of_small_edits G H
    (fun j => homFreeCore F hF (G j)) (fun j => homFreeCore F hF (H j))
    (tendsto_editDistance_homFreeCore F hk hF n G hn hG)
    (tendsto_editDistance_homFreeCore F hk hF n H hn hH) hε hsep
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  exact eventually_lower_editDistance_roundedJoin (by omega) hqk M.root_pos M.data_pos
    M.sum_one hn (fun j => homFreeCore F hF (G j)) (fun j => homFreeCore F hF (H j))
    (half_pos hε) hc

end SingletonTransfer.KGraph
