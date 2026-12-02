module

public import SingletonTransfer.Regularity.FaceRefinementFamily

/-!
# Uniform size bounds for iterated face refinement

A constituent with at most `t` labels on every face has at most `t^k`
profiles. Splitting by `q` tests for each old profile therefore increases
each face size to at most `t * 2^(t^k*q)`. Iterating this scalar bound keeps
all size choices independent of the cluster orders.
-/

@[expose] public section

namespace SingletonTransfer.Regularity

open scoped BigOperators

/-- The label bound after a specified number of constituent refinements. -/
def faceRefinementBound (k q t : ℕ) : ℕ → ℕ
  | 0 => t
  | n + 1 =>
    faceRefinementBound k q t n * 2 ^ (faceRefinementBound k q t n ^ k * q)

@[simp] theorem faceRefinementBound_zero (k q t : ℕ) :
    faceRefinementBound k q t 0 = t := rfl

@[simp] theorem faceRefinementBound_succ (k q t n : ℕ) :
    faceRefinementBound k q t (n + 1) =
      faceRefinementBound k q t n * 2 ^ (faceRefinementBound k q t n ^ k * q) := rfl

theorem faceRefinementBound_le_succ (k q t n : ℕ) :
    faceRefinementBound k q t n ≤ faceRefinementBound k q t (n + 1) := by
  have hp : 1 ≤ 2 ^ (faceRefinementBound k q t n ^ k * q) :=
    Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by decide))
  simpa only [faceRefinementBound_succ, Nat.mul_one] using
    Nat.mul_le_mul_left (faceRefinementBound k q t n) hp

theorem faceRefinementBound_monotone (k q t : ℕ) :
    Monotone (faceRefinementBound k q t) :=
  monotone_nat_of_le_succ (faceRefinementBound_le_succ k q t)

theorem le_faceRefinementBound (k q t n : ℕ) : t ≤ faceRefinementBound k q t n :=
  faceRefinementBound_monotone k q t (Nat.zero_le n)

namespace FacePartition

universe u v

variable {k : ℕ} {I : Type u} [LinearOrder I] {V : I → Type v}

/-- A constituent profile chooses one of at most `t` labels on each face. -/
theorem profile_card_le (P : FacePartition k I V) {t : ℕ}
    (ht : ∀ X, P.size X ≤ t) (e : Face k I) :
    Fintype.card (P.Profile e) ≤ t ^ k := by
  rw [P.profile_card]
  calc
    _ ≤ ∏ _i : Fin k, t := Finset.prod_le_prod (fun i _ => ht _)
    _ = t ^ k := by simp

/-- The profile-indexed witness refinement obeys the scalar one-step bound. -/
theorem refineWitnessFamily_size_le_uniform [∀ i, Fintype (V i)]
    (P : FacePartition k I V) {q t : ℕ} (ht : ∀ X, P.size X ≤ t)
    (e : Face k I)
    (S : P.Profile e → ∀ X : Face (k - 1) I,
      Fin q → Finset (LocalVertices V X.val))
    (X : Face (k - 1) I) :
    (P.refineWitnessFamily S).size X ≤ t * 2 ^ (t ^ k * q) := by
  refine (P.refineWitnessFamily_size_le S X).trans ?_
  apply Nat.mul_le_mul (ht X)
  exact Nat.pow_le_pow_right (by decide : 1 ≤ (2 : ℕ))
    (Nat.mul_le_mul_right q (P.profile_card_le ht e))

end FacePartition
end SingletonTransfer.Regularity
