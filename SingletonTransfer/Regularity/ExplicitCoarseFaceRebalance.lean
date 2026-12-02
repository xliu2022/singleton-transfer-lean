module

public import SingletonTransfer.Regularity.ExplicitCoarseRebalance

/-! Uniform face concentration with the displayed coarse source tolerance. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Regularity
open scoped BigOperators
open FacePartition
universe u v

theorem explicit_coarse_rebalance_face_parameters
    (c k : ℕ) (hc : 0 < c) (hk : 1 ≤ k)
    {γ ν ρcoarse : ℝ} (hγ : 0 < γ) (hν : 0 < ν) (hρcoarse : 0 < ρcoarse) :
    let δ := coarseRebalanceTolerance c γ ρcoarse
    0 < δ ∧
      ∀ L : ℕ, ∃ ρfine : ℝ, 0 < ρfine ∧
        (L : ℝ) * ρfine ≤ γ ^ 2 * ρcoarse / 8 ∧
        ∀ (s : ℕ) (I : Type u) [Fintype I] [LinearOrder I],
          ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
            ((L : ℝ) ≤ γ ^ 2 * ρcoarse * (n : ℝ) ^ k / 8 ∧
              (c : ℝ) * L / 2 ≤ ν * (n : ℝ) ^ k / 2 ∧
              ∀ m : ℝ, ρcoarse * (n : ℝ) ^ k ≤ m →
                ((c : ℝ) * ((c : ℝ) + 1) * δ + (c : ℝ) * δ) * m +
                  ((c : ℝ) * δ + (L : ℝ) * ρfine) * (n : ℝ) ^ k + L ≤ γ ^ 2 * m) ∧
            ∀ (V : I → Type v) [∀ i, Fintype (V i)],
              (∀ i, Fintype.card (V i) ≤ n) →
              ∀ (e : Face k I) (E Ω : Finset (LocalVertices V e.val)), E ⊆ Ω →
                ρfine * (n : ℝ) ^ k ≤ Ω.card →
                Ω.Nonempty ∧ (c : ℝ) ≤ δ * Ω.card ∧
                  (E.Nonempty → 2 * (c : ℝ) *
                    ((faceTestFamily (V := V) s e).card + 1) *
                      Real.exp (-2 * (δ * Ω.card) ^ 2 / E.card) < 1) := by
  let δ := coarseRebalanceTolerance c γ ρcoarse
  obtain ⟨hδ,hparams⟩ := explicit_coarse_rebalance_parameters c k hk hγ hν hρcoarse
  refine ⟨hδ, ?_⟩
  intro L
  obtain ⟨ρfine, hρfine, hsmall, Nbudget, hNbudget, hbudget⟩ := hparams L
  refine ⟨ρfine, hρfine, hsmall, ?_⟩
  intro s I instI instOrder
  obtain ⟨Nsplit, hsplit⟩ :=
    RandomSplit.exists_uniform_face_split_budget.{u, v} k c s I hk hc hδ hρfine
  refine ⟨max Nbudget Nsplit,
    lt_of_lt_of_le hNbudget (Nat.le_max_left _ _), ?_⟩
  intro n hn
  refine ⟨hbudget n ((Nat.le_max_left _ _).trans hn), ?_⟩
  intro V instV hsize e E Ω hEΩ hlarge
  exact hsplit n ((Nat.le_max_right _ _).trans hn) V hsize e E Ω hEΩ hlarge

end SingletonTransfer.Regularity
