module

public import SingletonTransfer.Regularity.EnergyStabilization
public import Mathlib.Logic.Relation

/-!
# Constructing a bounded stopping step with a controlled energy loss

Each step first produces an intermediate object, whose old-source energy
gain is tested, and then a new admissible state. The passage to the new
state may lose at most `loss`. The iteration is constructed from the
one-step existence premise; no sequence is supplied. Only step calls whose
input size lies in the final finite bound are needed. Reachability from the
initial state and the requested invariant are retained.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

universe u v

variable {S : Type u} {J : Type v}

/-- A constructed finite iteration either stops at a bounded old-source
gain or accumulates the net gain `ε - loss` at an admissible reachable state. -/
theorem exists_lossy_stable_step_or_energy
    (size : S → J → ℕ) (energy : S → ℝ) (Inv : S → Prop)
    (Next : S → S → S → Prop)
    (hnonneg : ∀ P, Inv P → 0 ≤ energy P)
    (step : ℕ → ℕ) (U : ℕ)
    (hstep : ∀ P, Inv P → ∀ t, t ≤ U → (∀ j, size P j ≤ t) →
      ∃ R Q, Inv Q ∧ Next P R Q ∧
        (∀ j, size R j ≤ step t) ∧ ∀ j, size Q j ≤ step t)
    (loss : ℝ)
    (hloss : ∀ P R Q, Inv P → Inv Q → Next P R Q → energy R ≤ energy Q + loss)
    (P₀ : S) (hP₀ : Inv P₀) {t : ℕ} (ht : ∀ j, size P₀ j ≤ t)
    (ε : ℝ) (n : ℕ) (hbound : stabilizationBound step t n ≤ U) :
    (∃ P R Q,
      Relation.ReflTransGen (fun A B => ∃ C, Inv B ∧ Next A C B) P₀ P ∧
      Inv P ∧ Inv Q ∧ Next P R Q ∧
      (∀ j, size P j ≤ stabilizationBound step t n) ∧
      (∀ j, size R j ≤ stabilizationBound step t n) ∧
      (∀ j, size Q j ≤ stabilizationBound step t n) ∧ energy R - energy P ≤ ε) ∨
    (∃ P,
      Relation.ReflTransGen (fun A B => ∃ C, Inv B ∧ Next A C B) P₀ P ∧
      Inv P ∧ (∀ j, size P j ≤ stabilizationBound step t n) ∧
        (ε - loss) * (n : ℝ) ≤ energy P) := by
  induction n with
  | zero =>
    exact Or.inr ⟨P₀, .refl, hP₀, ht, by simpa using hnonneg P₀ hP₀⟩
  | succ n ih =>
    have hb : stabilizationBound step t n ≤ U :=
      (stabilizationBound_le_succ step t n).trans hbound
    rcases ih hb with ⟨P, R, Q, hreach, hP, hQ, hnext, hsizeP, hsizeR, hsizeQ, hgap⟩ |
      ⟨P, hreach, hP, hsizeP, henergy⟩
    · exact Or.inl ⟨P, R, Q, hreach, hP, hQ, hnext,
        fun j => (hsizeP j).trans (stabilizationBound_le_succ step t n),
        fun j => (hsizeR j).trans (stabilizationBound_le_succ step t n),
        fun j => (hsizeQ j).trans (stabilizationBound_le_succ step t n), hgap⟩
    · obtain ⟨R, Q, hQ, hnext, hsizeR, hsizeQ⟩ :=
        hstep P hP (stabilizationBound step t n) hb hsizeP
      have hRbound : ∀ j, size R j ≤ stabilizationBound step t (n + 1) :=
        fun j => (hsizeR j).trans (step_stabilizationBound_le step t n)
      have hQbound : ∀ j, size Q j ≤ stabilizationBound step t (n + 1) :=
        fun j => (hsizeQ j).trans (step_stabilizationBound_le step t n)
      by_cases hgap : energy R - energy P ≤ ε
      · exact Or.inl ⟨P, R, Q, hreach, hP, hQ, hnext,
          fun j => (hsizeP j).trans (stabilizationBound_le_succ step t n),
          hRbound, hQbound, hgap⟩
      · refine Or.inr ⟨Q, hreach.tail ⟨R, hQ, hnext⟩, hQ, hQbound, ?_⟩
        have hg := lt_of_not_ge hgap
        have hl := hloss P R Q hP hQ hnext
        rw [Nat.cast_add, Nat.cast_one]
        nlinarith only [hg, hl, henergy]

/-- A bounded-energy invariant forces a constructed stopping step. The
constructor is required only for input size bounds at most `U`; the
displayed final bound is verified before any such call. -/
theorem exists_bounded_lossy_stable_step
    (size : S → J → ℕ) (energy : S → ℝ) (Inv : S → Prop)
    (Next : S → S → S → Prop) {M : ℝ}
    (henergy : ∀ P, Inv P → energy P ∈ Set.Icc (0 : ℝ) M)
    (step : ℕ → ℕ) (U : ℕ)
    (hstep : ∀ P, Inv P → ∀ t, t ≤ U → (∀ j, size P j ≤ t) →
      ∃ R Q, Inv Q ∧ Next P R Q ∧
        (∀ j, size R j ≤ step t) ∧ ∀ j, size Q j ≤ step t)
    (loss : ℝ)
    (hloss : ∀ P R Q, Inv P → Inv Q → Next P R Q → energy R ≤ energy Q + loss)
    (P₀ : S) (hP₀ : Inv P₀) {t : ℕ} (ht : ∀ j, size P₀ j ≤ t)
    (ε : ℝ) (L : ℕ) (hbound : stabilizationBound step t L ≤ U)
    (hL : M < (ε - loss) * (L : ℝ)) :
    ∃ P R Q,
      Relation.ReflTransGen (fun A B => ∃ C, Inv B ∧ Next A C B) P₀ P ∧
      Inv P ∧ Inv Q ∧ Next P R Q ∧
      (∀ j, size P j ≤ stabilizationBound step t L) ∧
      (∀ j, size R j ≤ stabilizationBound step t L) ∧
      (∀ j, size Q j ≤ stabilizationBound step t L) ∧ energy R - energy P ≤ ε := by
  obtain hgood | ⟨P, _hreach, hP, _hsize, hlarge⟩ :=
    exists_lossy_stable_step_or_energy size energy Inv Next
      (fun P hP => (henergy P hP).1) step U hstep loss hloss P₀ hP₀ ht ε L hbound
  · exact hgood
  · exact (not_lt_of_ge (hlarge.trans (henergy P hP).2) hL).elim

end SingletonTransfer.Regularity
