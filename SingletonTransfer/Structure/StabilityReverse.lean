module

public import SingletonTransfer.Structure.StabilityPullback
public import SingletonTransfer.Structure.OptimalMasses
public import SingletonTransfer.Structure.JoinLifting
public import SingletonTransfer.Structure.JoinEditLimits

/-!
# Unconditional reverse transfer of stability

This instantiates the minimizer argument with the actual forbidden graph,
actual optimal masses, actual integer-rounded joins, hom-free cleanup,
and the proved finite inverse edit estimate. No near-extremal or metric
transfer assertion remains as an external premise.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.KGraph

attribute [local instance] Classical.propDecidable

universe u v
variable {k q : ℕ} {ι : Type u} {C : ι → Type v}
  [Fintype ι] [Nonempty ι] [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]

theorem stableWith_data_of_forbiddenGraph
    (F : ∀ i, KGraph k (C i)) (hF : ∀ i, (F i).edges.Nonempty) (hk : 3 ≤ k)
    (q : ℕ) (hq : Structure.forbiddenThreshold k C ≤ q) {t : ℕ}
    (hstable : StableWith (fun _ : Unit => Structure.forbiddenGraph F hF hk q hq) t) :
    StableWith F t := by
  let M := Structure.optimalJoinMasses F hF hk q hq
  have hqk := (Structure.proposition_2_3.{u, v, 0} F hF hk q hq).1
  obtain ⟨K, hK, n₀, hbound⟩ := exists_uniform_roundedJoin_reverse_bound hk hqk
    M.root_pos M.data_pos M.sum_one
  apply stableWith_of_nearExtremal_lift F
    (fun _ : Unit => Structure.forbiddenGraph F hF hk q hq) hk hF
    (roundedJoinOrder q M.rootMass M.dataMass)
    (fun _ B => roundedJoin q M.rootMass M.dataMass B)
    ?_ hK n₀ ?_ hstable
  · intro n B hB hhom
    exact nearExtremal_roundedJoin hF hk hq M.root_pos.le M.data_pos M.sum_one
      M.maximizes hB hhom
  · intro n hn B D _ _
    exact hbound n hn B D

/-- The stability number of the data family cannot exceed that of its single
forbidden hypergraph, including infinite target stability. -/
theorem stabilityNumber_data_le_forbiddenGraph
    (F : ∀ i, KGraph k (C i)) (hF : ∀ i, (F i).edges.Nonempty) (hk : 3 ≤ k)
    (q : ℕ) (hq : Structure.forbiddenThreshold k C ≤ q) :
    stabilityNumber F ≤
      stabilityNumber (fun _ : Unit => Structure.forbiddenGraph F hF hk q hq) := by
  let H := fun _ : Unit => Structure.forbiddenGraph F hF hk q hq
  by_cases hex : ∃ t, StableWith H t
  · have h := stableWith_data_of_forbiddenGraph F hF hk q hq (Nat.find_spec hex)
    have hle := stabilityNumber_le_of_stableWith h
    have he : stabilityNumber H = (Nat.find hex : ℕ∞) := by
      simp only [stabilityNumber, dite_eq_left hex]
    rw [show (fun _ : Unit => Structure.forbiddenGraph F hF hk q hq) = H from rfl, he]
    exact hle
  · have he : stabilityNumber H = ⊤ := (stabilityNumber_eq_top_iff H).mpr hex
    rw [show (fun _ : Unit => Structure.forbiddenGraph F hF hk q hq) = H from rfl, he]
    exact le_top

end SingletonTransfer.KGraph
