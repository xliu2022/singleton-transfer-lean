module

public import SingletonTransfer.Density.UniformPartiteNetworkRemoval
public import SingletonTransfer.Density.PartiteThresholdPullback

/-! Weighted network removal for every actual finite uniform clone partition. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.WeightedPartite

open Regularity Regularity.UnaryPartition Reduced.Sampling

/-- One threshold works for every actual rational weighting represented by
uniform clone fibres, with no dependence on the number of base colours. -/
theorem exists_partition_network_removal {k h : ℕ}
    (F : KGraph k (Fin h)) (hk : 3 ≤ k) (hF : F.edges.Nonempty)
    {a : ℝ} (ha : 0 < a) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
      ∀ P : UnaryPartition (Fin n), ∀ R : Network k (Fin h) (Fin P.size),
        copyDensity F R P.labelMass ≤ δ →
          ∃ S : Network k (Fin h) (Fin P.size),
            (∀ e, S e ⊆ R e) ∧ copies F S = ∅ ∧ editCost R S P.labelMass ≤ a := by
  let θ : ℝ := 1 / ((F.edges.card : ℝ)+1)
  have he : (0 : ℝ) < F.edges.card := Nat.cast_pos.mpr hF.card_pos
  have hden : (0 : ℝ) < (F.edges.card : ℝ)+1 := by positivity
  have hθ : 0 < θ := div_pos zero_lt_one hden
  have hθone : θ < 1 := (div_lt_one hden).mpr (by linarith)
  have hbudget : (F.edges.card : ℝ) * θ < 1 := by
    rw [mul_one_div]
    exact (div_lt_one hden).mpr (by linarith)
  obtain ⟨δ, hδ, N, hN, hrun⟩ := exists_uniform_network_removal_unconditional F hk hF (mul_pos hθ ha)
  refine ⟨δ, hδ, N, hN, ?_⟩
  intro n hn P R hcopy
  let : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (hN.trans_le hn)
  have hclone : copyDensity F (clone R P.label) (uniformWeight (Fin n)) ≤ δ := by
    rw [copyDensity_clone_uniform]
    exact hcopy
  obtain ⟨S, _hS, hfree, hcost⟩ := hrun n hn (clone R P.label) hclone
  refine ⟨thresholdPullback P R S θ, thresholdPullback_subset P R S θ,
    thresholdPullback_free F P R S hθone hbudget hfree, ?_⟩
  exact (mul_le_mul_iff_right₀ hθ).mp
    ((thresholdPullback_cost P R S θ).trans hcost)

end SingletonTransfer.WeightedPartite
