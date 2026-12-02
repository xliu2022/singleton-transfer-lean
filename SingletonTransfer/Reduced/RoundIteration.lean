module

public import SingletonTransfer.Reduced.RoundStep

/-!
# Iterating simultaneous sampling on nested index sets

The sample length and number of rounds are fixed before the final index-set
size. The induction chooses only larger intermediate index thresholds. At
each step the previous mixed-density invariant survives on the new subset.
-/

@[expose] public section

namespace SingletonTransfer.ReducedGraph

universe u

/-- Any prescribed number of rounds can be performed while retaining an
arbitrarily large specified number of final indices. -/
theorem exists_rounds_subset {k r t : ℕ}
    (hk : 3 ≤ k) (hr : 0 < r) (ht : 0 < t) {δ : ℝ} (hδ : 0 ≤ δ)
    (hbudget : ((r ^ k : ℕ) : ℝ) ^ (k - 1) * Real.exp (-2 * δ ^ 2 * t) ≤
      1 / (3 * (k : ℝ)))
    (j : ℕ) (hjr : j ≤ r) (m : ℕ) (hkm : k ≤ m) :
    ∃ N₀ : ℕ, ∀ (I : Type u) [LinearOrder I] (Q : Finset I), N₀ ≤ Q.card →
      ∀ (R : ReducedGraph k I) (d : ℝ), R.UniformDense d →
        ∃ M : Finset I, M ⊆ Q ∧ M.card = m ∧
          ∃ σ : R.RoundSamples t, R.RoundInvariant σ d δ j M := by
  classical
  induction j generalizing m with
  | zero =>
    refine ⟨m, ?_⟩
    intro I _ Q hQ R d hR
    obtain ⟨M, hMQ, hM⟩ := Finset.exists_subset_card_eq hQ
    let σ : R.RoundSamples t := fun _ X _ => R.defaultSection X
    exact ⟨M, hMQ, hM, σ, hR.roundInvariant_zero σ δ M⟩
  | succ j ih =>
    obtain ⟨Nstep, hstep⟩ := exists_round_step_subset hk hr ht hδ hbudget m hkm
    obtain ⟨N₀, hN₀⟩ := ih (by omega : j ≤ r) (max k Nstep) (le_max_left _ _)
    refine ⟨N₀, ?_⟩
    intro I _ Q hQ R d hR
    obtain ⟨Q', hQ'Q, hQ', σ, hσ⟩ := hN₀ I Q hQ R d hR
    have hsize : Nstep ≤ Q'.card := by rw [hQ']; exact le_max_right _ _
    obtain ⟨M, hMQ', hM, S, hS⟩ :=
      hstep I Q' hsize R σ j (by omega : j < r) d hσ
    exact ⟨M, hMQ'.trans hQ'Q, hM, Function.update σ j S, hS⟩

end SingletonTransfer.ReducedGraph
