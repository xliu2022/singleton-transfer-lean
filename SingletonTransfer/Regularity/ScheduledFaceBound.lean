module

public import SingletonTransfer.Regularity.FaceRegularityBound
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Bounds for a test count depending on the output partition

An arbitrary schedule may depend on the entire vector of face-class sizes.
Its maximum over the finite box `[0,s]` controls every partition with at most
`s` classes on each face. This bound imposes no monotonicity on the schedule.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

universe u

attribute [local instance] Classical.propDecidable

variable {J : Type u} [Fintype J]

/-- The largest requested test count among all size vectors bounded by `s`. -/
def testScheduleBound (r : (J → ℕ) → ℕ) (s : ℕ) : ℕ :=
  Finset.univ.sup fun a : J → Fin (s + 1) => r (fun j => (a j).val)

/-- Any actual bounded vector is among the vectors defining the envelope. -/
theorem testSchedule_le (r : (J → ℕ) → ℕ) (a : J → ℕ) {s : ℕ}
    (ha : ∀ j, a j ≤ s) : r a ≤ testScheduleBound r s := by
  let b : J → Fin (s + 1) := fun j => ⟨a j, Nat.lt_succ_of_le (ha j)⟩
  exact Finset.le_sup (f := fun b : J → Fin (s + 1) => r (fun j => (b j).val))
    (Finset.mem_univ b)

/-- The finite envelope is monotone, even when the supplied schedule is not. -/
theorem testScheduleBound_mono (r : (J → ℕ) → ℕ) : Monotone (testScheduleBound r) := by
  intro s t hst
  apply Finset.sup_le
  intro a _
  exact testSchedule_le r (fun j => (a j).val)
    (fun j => (Nat.le_of_lt_succ (a j).is_lt).trans hst)

@[simp] theorem testScheduleBound_const (q s : ℕ) :
    testScheduleBound (J := J) (fun _ => q) s = q := by
  apply Nat.le_antisymm
  · apply Finset.sup_le
    intro a _
    exact Nat.le_refl q
  · exact testSchedule_le (fun _ : J → ℕ => q) (fun _ => 0) (fun _ => Nat.zero_le s)

/-- A common size bound allowing the number of tests to change at every step. -/
def scheduledFaceRefinementBound (k : ℕ) (r : (J → ℕ) → ℕ) (t : ℕ) : ℕ → ℕ
  | 0 => t
  | n + 1 =>
    scheduledFaceRefinementBound k r t n *
      2 ^ (scheduledFaceRefinementBound k r t n ^ k *
        testScheduleBound r (scheduledFaceRefinementBound k r t n))

@[simp] theorem scheduledFaceRefinementBound_zero (k : ℕ) (r : (J → ℕ) → ℕ) (t : ℕ) :
    scheduledFaceRefinementBound k r t 0 = t := rfl

@[simp] theorem scheduledFaceRefinementBound_succ (k : ℕ) (r : (J → ℕ) → ℕ) (t n : ℕ) :
    scheduledFaceRefinementBound k r t (n + 1) =
      scheduledFaceRefinementBound k r t n *
        2 ^ (scheduledFaceRefinementBound k r t n ^ k *
          testScheduleBound r (scheduledFaceRefinementBound k r t n)) := rfl

theorem scheduledFaceRefinementBound_le_succ (k : ℕ) (r : (J → ℕ) → ℕ) (t n : ℕ) :
    scheduledFaceRefinementBound k r t n ≤ scheduledFaceRefinementBound k r t (n + 1) := by
  have hp : 1 ≤ 2 ^ (scheduledFaceRefinementBound k r t n ^ k *
      testScheduleBound r (scheduledFaceRefinementBound k r t n)) :=
    Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by decide))
  simpa only [scheduledFaceRefinementBound_succ, Nat.mul_one] using
    Nat.mul_le_mul_left (scheduledFaceRefinementBound k r t n) hp

theorem scheduledFaceRefinementBound_monotone (k : ℕ) (r : (J → ℕ) → ℕ) (t : ℕ) :
    Monotone (scheduledFaceRefinementBound k r t) :=
  monotone_nat_of_le_succ (scheduledFaceRefinementBound_le_succ k r t)

theorem le_scheduledFaceRefinementBound (k : ℕ) (r : (J → ℕ) → ℕ) (t n : ℕ) :
    t ≤ scheduledFaceRefinementBound k r t n :=
  scheduledFaceRefinementBound_monotone k r t (Nat.zero_le n)

/-- A constant schedule gives exactly the earlier fixed-test-count bound. -/
@[simp] theorem scheduledFaceRefinementBound_const (k q t n : ℕ) :
    scheduledFaceRefinementBound (J := J) k (fun _ => q) t n =
      faceRefinementBound k q t n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [scheduledFaceRefinementBound_succ, ih, testScheduleBound_const,
      faceRefinementBound_succ]

end SingletonTransfer.Regularity
