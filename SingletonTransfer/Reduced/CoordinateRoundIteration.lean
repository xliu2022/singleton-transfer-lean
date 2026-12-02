module

public import SingletonTransfer.Reduced.CoordinateRoundStep

/-!
# Iteration of coordinate-degree sampling on nested index sets

Only index thresholds are iterated. The numbers of rounds and occurrences,
and the exceptional-color allowance, are already fixed.
-/

@[expose] public section

namespace SingletonTransfer.ReducedGraph

open Reduced.Sampling

universe u

theorem exists_coordinate_rounds_subset {r t : ℕ} (ht : 0 < t) {δ η : ℝ}
    (hδ : 0 ≤ δ) (hη : 0 < η) (hbudget : coordinateSamplingBudget r t δ η)
    (j : ℕ) (hjr : j ≤ r) (m : ℕ) (hm : 3 ≤ m) :
    ∃ N₀ : ℕ, ∀ (I : Type u) [LinearOrder I] (Q : Finset I), N₀ ≤ Q.card →
      ∀ (R : ReducedGraph 3 I) (d : ℝ), R.CoordinateDense d →
        ∃ M : Finset I, M ⊆ Q ∧ M.card = m ∧
          ∃ σ : R.RoundSamples t, R.CoordinateRoundInvariant σ d δ η j M := by
  classical
  induction j generalizing m with
  | zero =>
    refine ⟨m, ?_⟩
    intro I _ Q hQ R d hR
    obtain ⟨M, hMQ, hM⟩ := Finset.exists_subset_card_eq hQ
    let σ : R.RoundSamples t := fun _ X _ => R.defaultSection X
    exact ⟨M, hMQ, hM, σ, hR.coordinateRoundInvariant_zero σ δ η M⟩
  | succ j ih =>
    obtain ⟨Nstep, hstep⟩ := exists_coordinate_round_step_subset ht hδ hη hbudget m hm
    obtain ⟨N₀, hN₀⟩ := ih (by omega : j ≤ r) (max 3 Nstep) (le_max_left _ _)
    refine ⟨N₀, ?_⟩
    intro I _ Q hQ R d hR
    obtain ⟨Q', hQ'Q, hQ', σ, hσ⟩ := hN₀ I Q hQ R d hR
    have hsize : Nstep ≤ Q'.card := by rw [hQ']; exact le_max_right _ _
    obtain ⟨M, hMQ', hM, S, hS⟩ :=
      hstep I Q' hsize R σ j (by omega : j ≤ r) d hσ
    exact ⟨M, hMQ'.trans hQ'Q, hM, Function.update σ j S, hS⟩

end SingletonTransfer.ReducedGraph
