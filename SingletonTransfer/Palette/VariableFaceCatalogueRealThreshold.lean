module

public import SingletonTransfer.Palette.VariableFaceCatalogue
public import Mathlib.Algebra.Order.Floor.Ring

/-!
# Real catalogue thresholds are finite integer cutoffs

Membership tests compare integer degrees and link sizes with `d*n`.
Thus every real threshold has exactly the same list as the rational
threshold `ceil(d*n)/n`. The enumerator itself still takes ordinary
rational data; this theorem identifies its exact real-threshold list.
-/

@[expose] public section

namespace SingletonTransfer.VariableFaceCatalogue

universe u

variable {s n T : ℕ} {B : Type u} [Fintype B] [DecidableEq B]

theorem exists_rational_threshold_equivalent (G : KGraph (s + 1) B)
    (R : Finset (Face s B)) (d : ℝ) (hn : 0 < n) :
    ∃ q : ℚ, ∀ p : Code s n T B,
      p ∈ candidates G R q ↔ RealValid G R d p := by
  let z : ℤ := Int.ceil (d * n)
  let q : ℚ := z / n
  have hq (j : ℕ) : (q : ℝ) * n ≤ (j : ℝ) ↔ d * n ≤ j := by
    have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
    have hval : (q : ℝ) * n = z := by
      dsimp only [q]
      push_cast
      exact div_mul_cancel₀ _ hn0
    rw [hval]
    have h : z ≤ (j : ℤ) ↔ d * n ≤ (j : ℝ) := by
      simpa only [z, Int.cast_natCast] using (Int.ceil_le (a := d * n) (z := (j : ℤ)))
    exact (Int.cast_le (R := ℝ)).trans h
  refine ⟨q, ?_⟩
  intro p
  rw [mem_candidates]
  unfold RealValid
  constructor
  · rintro ⟨hdeg, hmarg, hlinks, hempty⟩
    refine ⟨?_, hmarg, ?_, hempty⟩
    · intro U hU
      exact (hq _).mp (hdeg U hU)
    · intro U hU
      exact (hq _).mp (hlinks U hU)
  · rintro ⟨hdeg, hmarg, hlinks, hempty⟩
    refine ⟨?_, hmarg, ?_, hempty⟩
    · intro U hU
      exact (hq _).mpr (hdeg U hU)
    · intro U hU
      exact (hq _).mpr (hlinks U hU)

end SingletonTransfer.VariableFaceCatalogue
