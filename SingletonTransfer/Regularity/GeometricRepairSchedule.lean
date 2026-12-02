module

public import SingletonTransfer.Regularity.ScheduledFaceBound
public import Mathlib.Logic.Relation

/-!
# Backward class-order schedules for geometric repair

The next complexity bound is chosen before the requested class-order
divisor. This allows the next-stage order cutoff to be included in that
divisor. A positive output class order divisible by the requested divisor
then meets the next cutoff. Finite configuration boxes remove any
monotonicity assumption on the supplied bounds and cutoffs.

The stopping theorem constructs a finite reachable iteration from the
one-step contract. It allows stage-dependent invariants and an early good
branch. The geometric one-step constructor itself remains an explicit
input, rather than being inferred from a numerical energy inequality.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.GeometricRepairSchedule

universe u v

variable {J : Type u} [Fintype J]

/-- A forward finite box for each stage, independent of class-order divisors. -/
def complexityBound (step : ℕ → (J → ℕ) → ℕ) (t : ℕ) : ℕ → ℕ
  | 0 => t
  | i + 1 => max (complexityBound step t i)
      (testScheduleBound (step i) (complexityBound step t i))

@[simp] theorem complexityBound_zero (step : ℕ → (J → ℕ) → ℕ) (t : ℕ) :
    complexityBound step t 0 = t := rfl

@[simp] theorem complexityBound_succ (step : ℕ → (J → ℕ) → ℕ) (t i : ℕ) :
    complexityBound step t (i + 1) = max (complexityBound step t i)
      (testScheduleBound (step i) (complexityBound step t i)) := rfl

theorem complexityBound_le_succ (step : ℕ → (J → ℕ) → ℕ) (t i : ℕ) :
    complexityBound step t i ≤ complexityBound step t (i + 1) :=
  Nat.le_max_left _ _

theorem complexityBound_monotone (step : ℕ → (J → ℕ) → ℕ) (t : ℕ) :
    Monotone (complexityBound step t) :=
  monotone_nat_of_le_succ (complexityBound_le_succ step t)

/-- Every actual configuration in the current finite box has the next bound. -/
theorem step_le_complexityBound (step : ℕ → (J → ℕ) → ℕ) (t i : ℕ)
    (a : J → ℕ) (ha : ∀ j, a j ≤ complexityBound step t i) :
    step i a ≤ complexityBound step t (i + 1) :=
  (testSchedule_le (step i) a ha).trans (Nat.le_max_right _ _)

/-- The future order requirement is computed first, then included in the
current requested divisor, and finally used in the current input cutoff. -/
def requiredOrder (B : ℕ → ℕ) (cutoff : ℕ → (J → ℕ) → ℕ → ℕ)
    (terminal : ℕ → (J → ℕ) → ℕ) (d : ℕ) : ℕ → ℕ → ℕ
  | 0, i => max 1 (testScheduleBound (terminal i) (B i))
  | n + 1, i => max 1 (testScheduleBound
      (fun a => cutoff i a (d * requiredOrder B cutoff terminal d n (i + 1))) (B i))

@[simp] theorem requiredOrder_zero (B : ℕ → ℕ)
    (cutoff : ℕ → (J → ℕ) → ℕ → ℕ) (terminal : ℕ → (J → ℕ) → ℕ) (d i : ℕ) :
    requiredOrder B cutoff terminal d 0 i =
      max 1 (testScheduleBound (terminal i) (B i)) := rfl

@[simp] theorem requiredOrder_succ (B : ℕ → ℕ)
    (cutoff : ℕ → (J → ℕ) → ℕ → ℕ) (terminal : ℕ → (J → ℕ) → ℕ)
    (d n i : ℕ) :
    requiredOrder B cutoff terminal d (n + 1) i = max 1 (testScheduleBound
      (fun a => cutoff i a (d * requiredOrder B cutoff terminal d n (i + 1))) (B i)) := rfl

theorem requiredOrder_pos (B : ℕ → ℕ)
    (cutoff : ℕ → (J → ℕ) → ℕ → ℕ) (terminal : ℕ → (J → ℕ) → ℕ)
    (d n i : ℕ) : 0 < requiredOrder B cutoff terminal d n i := by
  cases n <;> exact lt_of_lt_of_le (by decide : 0 < 1) (Nat.le_max_left _ _)

/-- A single finite envelope pays the current cutoff for every actual
configuration in the current numerical box. -/
theorem cutoff_le_requiredOrder (B : ℕ → ℕ)
    (cutoff : ℕ → (J → ℕ) → ℕ → ℕ) (terminal : ℕ → (J → ℕ) → ℕ)
    (d n i : ℕ) (a : J → ℕ) (ha : ∀ j, a j ≤ B i) :
    cutoff i a (d * requiredOrder B cutoff terminal d n (i + 1)) ≤
      requiredOrder B cutoff terminal d (n + 1) i :=
  (testSchedule_le
    (fun z => cutoff i z (d * requiredOrder B cutoff terminal d n (i + 1))) a ha).trans
      (Nat.le_max_right _ _)

theorem terminal_le_requiredOrder (B : ℕ → ℕ)
    (cutoff : ℕ → (J → ℕ) → ℕ → ℕ) (terminal : ℕ → (J → ℕ) → ℕ)
    (d i : ℕ) (a : J → ℕ) (ha : ∀ j, a j ≤ B i) :
    terminal i a ≤ requiredOrder B cutoff terminal d 0 i :=
  (testSchedule_le (terminal i) a ha).trans (Nat.le_max_right _ _)

/-- Positive divisibility forces the actual next class order past the
already computed future threshold. No estimate inverting retained volume
and no monotonicity of the cutoff in its divisor is needed. -/
theorem next_order_le_of_dvd (B : ℕ → ℕ)
    (cutoff : ℕ → (J → ℕ) → ℕ → ℕ) (terminal : ℕ → (J → ℕ) → ℕ)
    {d h : ℕ} (hd : 0 < d) (hh : 0 < h) (n i : ℕ)
    (hdiv : d * requiredOrder B cutoff terminal d n (i + 1) ∣ h) :
    requiredOrder B cutoff terminal d n (i + 1) ≤ h := by
  have hmul : requiredOrder B cutoff terminal d n (i + 1) ≤
      d * requiredOrder B cutoff terminal d n (i + 1) := by
    simpa only [Nat.one_mul] using
      Nat.mul_le_mul_right (requiredOrder B cutoff terminal d n (i + 1)) hd
  exact hmul.trans (Nat.le_of_dvd hh hdiv)

variable {S : Type v}

/-- Each recorded transition retains its actual stage and invariant. -/
def IndexedStep (Inv : ℕ → S → Prop) (Next : ℕ → S → S → Prop)
    (P Q : ℕ × S) : Prop :=
  Q.1 = P.1 + 1 ∧ Inv Q.1 Q.2 ∧ Next P.1 P.2 Q.2

/-- A genuine divisibility-aware constructor yields either a reachable
early good state or a full finite iteration with accumulated energy and
the prescribed terminal class order. Only the first `L` constructors are used. -/
theorem exists_stop_or_energy
    (size : S → J → ℕ) (order : S → ℕ) (energy : S → ℝ)
    (Inv Good : ℕ → S → Prop) (Next : ℕ → S → S → Prop)
    (step : ℕ → (J → ℕ) → ℕ) (cutoff : ℕ → (J → ℕ) → ℕ → ℕ)
    (terminal : ℕ → (J → ℕ) → ℕ) (d : ℕ) (hd : 0 < d) (t L : ℕ)
    (hstep : ∀ i, i < L → ∀ P, Inv i P → ∀ D, 0 < D →
      cutoff i (size P) D ≤ order P →
      Good i P ∨ ∃ Q, Inv (i + 1) Q ∧ Next i P Q ∧
        0 < order Q ∧ D ∣ order Q ∧ ∀ j, size Q j ≤ step i (size P))
    (gain : ℝ)
    (hgain : ∀ i, i < L → ∀ P Q, Inv i P → Inv (i + 1) Q →
      Next i P Q → energy P + gain ≤ energy Q)
    (n i : ℕ) (hn : i + n ≤ L) (P : S) (hP : Inv i P)
    (hsize : ∀ j, size P j ≤ complexityBound step t i)
    (horder : requiredOrder (complexityBound step t) cutoff terminal d n i ≤ order P) :
    (∃ j, j < n ∧ ∃ Q,
      Relation.ReflTransGen (IndexedStep Inv Next) (i, P) (i + j, Q) ∧
      Inv (i + j) Q ∧ Good (i + j) Q ∧
      ∀ a, size Q a ≤ complexityBound step t (i + j)) ∨
    (∃ Q,
      Relation.ReflTransGen (IndexedStep Inv Next) (i, P) (i + n, Q) ∧
      Inv (i + n) Q ∧ (∀ a, size Q a ≤ complexityBound step t (i + n)) ∧
      terminal (i + n) (size Q) ≤ order Q ∧
      energy P + gain * (n : ℝ) ≤ energy Q) := by
  induction n generalizing i P with
  | zero =>
    refine Or.inr ⟨P, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [Nat.add_zero] using
        (Relation.ReflTransGen.refl :
          Relation.ReflTransGen (IndexedStep Inv Next) (i, P) (i, P))
    · simpa only [Nat.add_zero] using hP
    · simpa only [Nat.add_zero] using hsize
    · simpa only [Nat.add_zero] using
        (terminal_le_requiredOrder (complexityBound step t) cutoff terminal d i
          (size P) hsize).trans horder
    · simp
  | succ n ih =>
    let D := d * requiredOrder (complexityBound step t) cutoff terminal d n (i + 1)
    have hD : 0 < D := Nat.mul_pos hd
      (requiredOrder_pos (complexityBound step t) cutoff terminal d n (i + 1))
    have hcut : cutoff i (size P) D ≤ order P :=
      (cutoff_le_requiredOrder (complexityBound step t) cutoff terminal d n i
        (size P) hsize).trans horder
    have hi : i < L := by omega
    rcases hstep i hi P hP D hD hcut with hgood |
      ⟨Q, hQ, hNext, hQpos, hdiv, hQsize⟩
    · refine Or.inl ⟨0, by omega, P, ?_, ?_, ?_, ?_⟩
      · simpa only [Nat.add_zero] using
          (Relation.ReflTransGen.refl :
            Relation.ReflTransGen (IndexedStep Inv Next) (i, P) (i, P))
      · simpa only [Nat.add_zero] using hP
      · simpa only [Nat.add_zero] using hgood
      · simpa only [Nat.add_zero] using hsize
    · have hQbound : ∀ a, size Q a ≤ complexityBound step t (i + 1) :=
        fun a => (hQsize a).trans (step_le_complexityBound step t i (size P) hsize)
      have hQorder : requiredOrder (complexityBound step t) cutoff terminal d n (i + 1) ≤
          order Q := next_order_le_of_dvd (complexityBound step t) cutoff terminal
            hd hQpos n i hdiv
      have hreach : Relation.ReflTransGen (IndexedStep Inv Next) (i, P) (i + 1, Q) :=
        .single ⟨rfl, hQ, hNext⟩
      rcases ih (i + 1) (by omega) Q hQ hQbound hQorder with
        ⟨j, hj, R, hQR, hR, hgood, hRsize⟩ |
        ⟨R, hQR, hR, hRsize, hRorder, hRenergy⟩
      · have hidx : i + (j + 1) = (i + 1) + j := by omega
        refine Or.inl ⟨j + 1, by omega, R, ?_, ?_, ?_, ?_⟩
        · simpa only [hidx] using hreach.trans hQR
        · simpa only [hidx] using hR
        · simpa only [hidx] using hgood
        · simpa only [hidx] using hRsize
      · have hidx : i + (n + 1) = (i + 1) + n := by omega
        refine Or.inr ⟨R, ?_, ?_, ?_, ?_, ?_⟩
        · simpa only [hidx] using hreach.trans hQR
        · simpa only [hidx] using hR
        · simpa only [hidx] using hRsize
        · simpa only [hidx] using hRorder
        · have hg := hgain i hi P Q hP hQ hNext
          rw [Nat.cast_add, Nat.cast_one]
          nlinarith only [hg, hRenergy]

/-- Bounded original-host energy excludes a full run of high branches.
The initial class-order cutoff is computed from the finite future boxes
before the actual initial state is supplied. -/
theorem exists_stopping
    (size : S → J → ℕ) (order : S → ℕ) (energy : S → ℝ)
    (Inv Good : ℕ → S → Prop) (Next : ℕ → S → S → Prop)
    (step : ℕ → (J → ℕ) → ℕ) (cutoff : ℕ → (J → ℕ) → ℕ → ℕ)
    (terminal : ℕ → (J → ℕ) → ℕ) (d : ℕ) (hd : 0 < d) (t L : ℕ)
    (hstep : ∀ i, i < L → ∀ P, Inv i P → ∀ D, 0 < D →
      cutoff i (size P) D ≤ order P →
      Good i P ∨ ∃ Q, Inv (i + 1) Q ∧ Next i P Q ∧
        0 < order Q ∧ D ∣ order Q ∧ ∀ j, size Q j ≤ step i (size P))
    (gain capacity : ℝ)
    (henergy : ∀ i, i ≤ L → ∀ P, Inv i P → energy P ∈ Set.Icc (0 : ℝ) capacity)
    (hgain : ∀ i, i < L → ∀ P Q, Inv i P → Inv (i + 1) Q →
      Next i P Q → energy P + gain ≤ energy Q)
    (hL : capacity < gain * (L : ℝ))
    (P₀ : S) (hP₀ : Inv 0 P₀) (hsize : ∀ j, size P₀ j ≤ t)
    (horder : requiredOrder (complexityBound step t) cutoff terminal d L 0 ≤ order P₀) :
    ∃ i, i < L ∧ ∃ P,
      Relation.ReflTransGen (IndexedStep Inv Next) (0, P₀) (i, P) ∧
      Inv i P ∧ Good i P ∧
      ∀ j, size P j ≤ complexityBound step t L := by
  rcases exists_stop_or_energy size order energy Inv Good Next step cutoff terminal
    d hd t L hstep gain hgain L 0 (by omega) P₀ hP₀ hsize horder with
    ⟨i, hi, P, hreach, hP, hgood, hbound⟩ |
    ⟨P, _hreach, hP, _hbound, _hterminal, hlarge⟩
  · refine ⟨i, hi, P, ?_, ?_, ?_, ?_⟩
    · simpa only [Nat.zero_add] using hreach
    · simpa only [Nat.zero_add] using hP
    · simpa only [Nat.zero_add] using hgood
    · intro j
      exact (hbound j).trans
        (complexityBound_monotone step t (by omega : 0 + i ≤ L))
  · have h0 := (henergy 0 (Nat.zero_le L) P₀ hP₀).1
    have hcap := (henergy L (Nat.le_refl L) P (by simpa only [Nat.zero_add] using hP)).2
    linarith only [h0, hcap, hlarge, hL]

end SingletonTransfer.Regularity.GeometricRepairSchedule
