module

public import SingletonTransfer.Regularity.ScheduledFaceBound
public import SingletonTransfer.Regularity.FiniteEnergy

/-!
# Bounded energy stabilization across two partition scales

A refinement step may demand an arbitrarily small error depending on the
current coarse state. Its complexity bound is allowed to be nonmonotone.
Energy stabilization finds one coarse/fine pair with a prescribed small
energy gap; it does not claim the same error at the fine state's parameters.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

universe u v

/-- Keep a common upper bound for all states reached so far. -/
def stabilizationBound (step : ℕ → ℕ) (t : ℕ) : ℕ → ℕ
  | 0 => t
  | n + 1 => max (stabilizationBound step t n) (step (stabilizationBound step t n))

@[simp] theorem stabilizationBound_zero (step : ℕ → ℕ) (t : ℕ) :
    stabilizationBound step t 0 = t := rfl

@[simp] theorem stabilizationBound_succ (step : ℕ → ℕ) (t n : ℕ) :
    stabilizationBound step t (n + 1) =
      max (stabilizationBound step t n) (step (stabilizationBound step t n)) := rfl

theorem stabilizationBound_le_succ (step : ℕ → ℕ) (t n : ℕ) :
    stabilizationBound step t n ≤ stabilizationBound step t (n + 1) :=
  le_max_left _ _

theorem step_stabilizationBound_le (step : ℕ → ℕ) (t n : ℕ) :
    step (stabilizationBound step t n) ≤ stabilizationBound step t (n + 1) :=
  le_max_right _ _

theorem stabilizationBound_monotone (step : ℕ → ℕ) (t : ℕ) :
    Monotone (stabilizationBound step t) :=
  monotone_nat_of_le_succ (stabilizationBound_le_succ step t)

theorem le_stabilizationBound (step : ℕ → ℕ) (t n : ℕ) :
    t ≤ stabilizationBound step t n :=
  stabilizationBound_monotone step t (Nat.zero_le n)

section States

variable {S : Type u} {J : Type v}

/-- Either a bounded stable pair has appeared, or each failed step has
paid another full energy increment. Refinement retains the initial state. -/
theorem exists_stable_pair_or_energy
    (size : S → J → ℕ) (energy : S → ℝ) (Refines Next : S → S → Prop)
    (hrefl : ∀ P, Refines P P)
    (htrans : ∀ {P Q R}, Refines R Q → Refines Q P → Refines R P)
    (hnonneg : ∀ P, 0 ≤ energy P)
    (step : ℕ → ℕ)
    (hstep : ∀ P t, (∀ j, size P j ≤ t) →
      ∃ Q, Refines Q P ∧ Next P Q ∧ ∀ j, size Q j ≤ step t)
    (P₀ : S) {t : ℕ} (ht : ∀ j, size P₀ j ≤ t) (ε : ℝ) (n : ℕ) :
    (∃ P Q, Refines P P₀ ∧ Refines Q P ∧ Next P Q ∧
      (∀ j, size P j ≤ stabilizationBound step t n) ∧
      (∀ j, size Q j ≤ stabilizationBound step t n) ∧ energy Q - energy P ≤ ε) ∨
    (∃ P, Refines P P₀ ∧ (∀ j, size P j ≤ stabilizationBound step t n) ∧
      ε * (n : ℝ) ≤ energy P) := by
  induction n with
  | zero =>
    exact Or.inr ⟨P₀, hrefl P₀, ht, by simpa using hnonneg P₀⟩
  | succ n ih =>
    rcases ih with ⟨P, Q, hP, hQP, hnext, hsizeP, hsizeQ, hgap⟩ |
      ⟨P, hP, hsizeP, henergy⟩
    · exact Or.inl ⟨P, Q, hP, hQP, hnext,
        fun j => (hsizeP j).trans (stabilizationBound_le_succ step t n),
        fun j => (hsizeQ j).trans (stabilizationBound_le_succ step t n), hgap⟩
    · obtain ⟨Q, hQP, hnext, hsizeQ⟩ :=
        hstep P (stabilizationBound step t n) hsizeP
      have hQbound : ∀ j, size Q j ≤ stabilizationBound step t (n + 1) :=
        fun j => (hsizeQ j).trans (step_stabilizationBound_le step t n)
      by_cases hgap : energy Q - energy P ≤ ε
      · exact Or.inl ⟨P, Q, hP, hQP, hnext,
          fun j => (hsizeP j).trans (stabilizationBound_le_succ step t n),
          hQbound, hgap⟩
      · refine Or.inr ⟨Q, htrans hQP hP, hQbound, ?_⟩
        have hlarge := lt_of_not_ge hgap
        rw [Nat.cast_add, Nat.cast_one]
        nlinarith

/-- A bounded energy forces a coarse/fine pair with a small energy gap.
The number of outer steps depends only on the gap and the energy bound. -/
theorem exists_bounded_stable_pair
    (size : S → J → ℕ) (energy : S → ℝ) (Refines Next : S → S → Prop)
    (hrefl : ∀ P, Refines P P)
    (htrans : ∀ {P Q R}, Refines R Q → Refines Q P → Refines R P)
    {M : ℝ} (henergy : ∀ P, energy P ∈ Set.Icc (0 : ℝ) M)
    (step : ℕ → ℕ)
    (hstep : ∀ P t, (∀ j, size P j ≤ t) →
      ∃ Q, Refines Q P ∧ Next P Q ∧ ∀ j, size Q j ≤ step t)
    (P₀ : S) {t : ℕ} (ht : ∀ j, size P₀ j ≤ t)
    (ε : ℝ) (L : ℕ) (hL : M < ε * (L : ℝ)) :
    ∃ P Q, Refines P P₀ ∧ Refines Q P ∧ Next P Q ∧
      (∀ j, size P j ≤ stabilizationBound step t L) ∧
      (∀ j, size Q j ≤ stabilizationBound step t L) ∧ energy Q - energy P ≤ ε := by
  obtain hgood | ⟨P, _hP, _hsize, hlarge⟩ :=
    exists_stable_pair_or_energy size energy Refines Next hrefl htrans
      (fun P => (henergy P).1) step hstep P₀ ht ε L
  · exact hgood
  · exact (not_lt_of_ge (hlarge.trans (henergy P).2) hL).elim

end States

end SingletonTransfer.Regularity
