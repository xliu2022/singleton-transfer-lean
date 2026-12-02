module

public import SingletonTransfer.Palette.Lagrangian
public import SingletonTransfer.Weighted.MomentNumeric
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Rat.BigOperators
public import Mathlib.Algebra.BigOperators.Field

/-!
# Finite rational certificates for palette density

A fixed denominator is represented by bounded natural color counts. The
certificate is decidable by finite search and is preserved by homomorphisms.
-/

@[expose] public section

namespace SingletonTransfer

open scoped BigOperators

namespace MomentBounds

def rationalThreshold (k q : ℕ) : ℚ :=
  1 - (k.choose 2 : ℚ) / q +
    ((3 * k * (k.choose 3 + k.choose 4) + 1 : ℕ) : ℚ) / (q : ℚ) ^ 2

@[simp] theorem rationalThreshold_cast (k q : ℕ) :
    (rationalThreshold k q : ℝ) = threshold k (q : ℝ) := by
  simp [rationalThreshold, threshold, correction]

end MomentBounds

namespace Palette

universe u v
variable {k m : ℕ} {V : Type u} {W : Type v}

def rationalWeightedValue (P : Palette k V) (w : V → ℚ) : ℚ :=
  ∑ t ∈ P.tuples, ∏ i, w (t i)

@[simp] theorem rationalWeightedValue_cast (P : Palette k V) (w : V → ℚ) :
    (rationalWeightedValue P w : ℝ) = weightedValue P (fun x => (w x : ℝ)) := by
  simp [rationalWeightedValue, weightedValue]

variable [Fintype V]

/-- The count at each color is bounded by the common denominator. -/
def HasDenominatorWeight (P : Palette k V) (m : ℕ) (a : ℚ) : Prop :=
  ∃ n : V → Fin (m + 1), (∑ x, (n x).val) = m ∧
    a < rationalWeightedValue P (fun x => ((n x).val : ℚ) / (m : ℚ))

instance [DecidableEq V] (P : Palette k V) (m : ℕ) (a : ℚ) :
    Decidable (HasDenominatorWeight P m a) := by
  unfold HasDenominatorWeight
  infer_instance

/-- An equivalent real-valued formulation, with ordinary natural counts. -/
theorem hasDenominatorWeight_iff (P : Palette k V) (m : ℕ) (a : ℚ) :
    HasDenominatorWeight P m a ↔
      ∃ n : V → ℕ, (∑ x, n x) = m ∧
        (a : ℝ) < weightedValue P (fun x => (n x : ℝ) / (m : ℝ)) := by
  constructor
  · rintro ⟨n, hn, ha⟩
    refine ⟨fun x => (n x).val, hn, ?_⟩
    have h := (Rat.cast_lt (K := ℝ)).mpr ha
    simpa only [rationalWeightedValue_cast, Rat.cast_div, Rat.cast_natCast] using h
  · rintro ⟨n, hn, ha⟩
    have hnle (x : V) : n x ≤ m := by
      rw [← hn]
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)
    refine ⟨fun x => ⟨n x, Nat.lt_succ_of_le (hnle x)⟩, hn, ?_⟩
    apply (Rat.cast_lt (K := ℝ)).mp
    simpa only [rationalWeightedValue_cast, Rat.cast_div, Rat.cast_natCast] using ha

theorem isProbabilityWeight_of_counts {n : V → ℕ} (hm : 0 < m)
    (hn : ∑ x, n x = m) : IsProbabilityWeight (fun x => (n x : ℝ) / (m : ℝ)) := by
  constructor
  · intro x
    positivity
  · rw [← Finset.sum_div, ← Nat.cast_sum, hn]
    exact div_self (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm))

theorem HasDenominatorWeight.lagrangian_gt {P : Palette k V} {a : ℚ}
    (ha : HasDenominatorWeight P m a) (hm : 0 < m) : (a : ℝ) < lagrangian P := by
  obtain ⟨n, hn, hv⟩ := (hasDenominatorWeight_iff P m a).mp ha
  exact hv.trans_le (weightedValue_le_lagrangian P (isProbabilityWeight_of_counts hm hn))

section Push
variable [Fintype W] [DecidableEq W]

def pushCounts (f : V → W) (n : V → ℕ) (y : W) : ℕ :=
  ∑ x, if f x = y then n x else 0

theorem sum_pushCounts (f : V → W) (n : V → ℕ) :
    (∑ y, pushCounts f n y) = ∑ x, n x := by
  unfold pushCounts
  rw [Finset.sum_comm]
  simp

omit [Fintype W] in
theorem pushWeight_counts (f : V → W) (n : V → ℕ) (m : ℕ) :
    pushWeight f (fun x => (n x : ℝ) / (m : ℝ)) =
      fun y => (pushCounts f n y : ℝ) / (m : ℝ) := by
  classical
  funext y
  simp [pushWeight, pushCounts, Finset.sum_filter, Nat.cast_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : f x = y <;> simp [h]

/-- Push integer counts through the color map, retaining the denominator. -/
theorem HasDenominatorWeight.map {P : Palette k V} {Q : Palette k W} {a : ℚ}
    (ha : HasDenominatorWeight P m a) (f : Hom P Q) : HasDenominatorWeight Q m a := by
  obtain ⟨n, hn, hv⟩ := (hasDenominatorWeight_iff P m a).mp ha
  apply (hasDenominatorWeight_iff Q m a).mpr
  refine ⟨pushCounts f n, (sum_pushCounts f n).trans hn, ?_⟩
  have h := f.weightedValue_le (w := fun x => (n x : ℝ) / (m : ℝ))
    (fun x => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  rw [pushWeight_counts] at h
  exact hv.trans_le h

end Push
end Palette
end SingletonTransfer
