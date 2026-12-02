module

public import SingletonTransfer.Palette.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Tactic.Positivity

/-!
# Probability weights and palette polynomials

The value of a palette is the probability that independent colors, sampled from
one weight function, form an allowed ordered tuple. All sums below are finite.
-/

@[expose] public section

namespace SingletonTransfer.Palette

open scoped BigOperators

universe u v
variable {k : ℕ} {V : Type u} {W : Type v}

/-- The homogeneous polynomial associated with the allowed ordered tuples. -/
def weightedValue (P : Palette k V) (w : V → ℝ) : ℝ :=
  ∑ t ∈ P.tuples, ∏ i, w (t i)

@[simp] theorem weightedValue_empty (w : V → ℝ) :
    weightedValue (empty k V) w = 0 := by
  simp [weightedValue]

theorem weightedValue_nonneg (P : Palette k V) {w : V → ℝ}
    (hw : ∀ v, 0 ≤ w v) : 0 ≤ weightedValue P w := by
  exact Finset.sum_nonneg fun t _ => Finset.prod_nonneg fun i _ => hw (t i)

theorem weightedValue_mono {P Q : Palette k V} (hPQ : P.tuples ⊆ Q.tuples)
    {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) : weightedValue P w ≤ weightedValue Q w := by
  exact Finset.sum_le_sum_of_subset_of_nonneg hPQ
    (fun t _ _ => Finset.prod_nonneg fun i _ => hw (t i))

theorem weightedValue_smul (P : Palette k V) (c : ℝ) (w : V → ℝ) :
    weightedValue P (fun v => c * w v) = c ^ k * weightedValue P w := by
  simp only [weightedValue, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  rw [Finset.mul_sum]

section Finite
variable [Fintype V]

/-- Nonnegative weights with total mass one. -/
def IsProbabilityWeight (w : V → ℝ) : Prop :=
  (∀ v, 0 ≤ w v) ∧ ∑ v, w v = 1

theorem IsProbabilityWeight.le_one {w : V → ℝ} (hw : IsProbabilityWeight w) (v : V) :
    w v ≤ 1 := by
  rw [← hw.2]
  exact Finset.single_le_sum (fun x _ => hw.1 x) (Finset.mem_univ v)

theorem sum_tuple_weight (w : V → ℝ) :
    (∑ t : Fin k → V, ∏ i, w (t i)) = (∑ v, w v) ^ k :=
  (Fintype.sum_pow w k).symm

theorem weightedValue_le_mass_pow (P : Palette k V) {w : V → ℝ}
    (hw : ∀ v, 0 ≤ w v) : weightedValue P w ≤ (∑ v, w v) ^ k := by
  classical
  rw [← sum_tuple_weight]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun t _ _ => Finset.prod_nonneg fun i _ => hw (t i))

theorem weightedValue_le_one (P : Palette k V) {w : V → ℝ}
    (hw : IsProbabilityWeight w) : weightedValue P w ≤ 1 := by
  simpa [hw.2] using weightedValue_le_mass_pow P hw.1

/-- The complete relation on the given finite color set. -/
noncomputable def complete (k : ℕ) (V : Type u) [Fintype V] : Palette k V := by
  classical
  exact ⟨Finset.univ⟩

theorem weightedValue_complete (w : V → ℝ) :
    weightedValue (complete k V) w = (∑ v, w v) ^ k := by
  classical
  exact sum_tuple_weight w

theorem weightedValue_complete_eq_one {w : V → ℝ} (hw : IsProbabilityWeight w) :
    weightedValue (complete k V) w = 1 := by
  simp [weightedValue_complete, hw.2]

theorem isProbabilityWeight_single [DecidableEq V] (v : V) :
    IsProbabilityWeight (fun x => if x = v then 1 else 0) := by
  classical
  constructor
  · intro x
    by_cases hx : x = v <;> simp [hx]
  · simp

theorem exists_probabilityWeight [Nonempty V] :
    ∃ w : V → ℝ, IsProbabilityWeight w := by
  classical
  exact ⟨_, isProbabilityWeight_single (Classical.choice ‹Nonempty V›)⟩

end Finite

section Pushforward
variable [Fintype V]

/-- The mass at a target color is the total mass in its fiber. -/
noncomputable def pushWeight (f : V → W) (w : V → ℝ) (y : W) : ℝ := by
  classical
  exact ∑ x ∈ Finset.univ.filter (fun x => f x = y), w x

theorem pushWeight_nonneg (f : V → W) {w : V → ℝ} (hw : ∀ x, 0 ≤ w x) :
    ∀ y, 0 ≤ pushWeight f w y := by
  intro y
  exact Finset.sum_nonneg fun x _ => hw x

theorem sum_pushWeight [Fintype W] (f : V → W) (w : V → ℝ) :
    ∑ y, pushWeight f w y = ∑ x, w x := by
  classical
  simp only [pushWeight, Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

theorem IsProbabilityWeight.pushWeight [Fintype W] {w : V → ℝ} (hw : IsProbabilityWeight w)
    (f : V → W) : IsProbabilityWeight (pushWeight f w) := by
  exact ⟨pushWeight_nonneg f hw.1, (sum_pushWeight f w).trans hw.2⟩

/-- Expanding a product of fiber masses accounts for every source tuple once. -/
theorem prod_pushWeight [DecidableEq W] (f : V → W) (w : V → ℝ) (t : Fin k → W) :
    (∏ i, pushWeight f w (t i)) =
      ∑ s : Fin k → V, if f ∘ s = t then ∏ i, w (s i) else 0 := by
  classical
  simp only [pushWeight, Finset.sum_filter]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro s _
  by_cases h : f ∘ s = t
  · have hpoint : ∀ i, f (s i) = t i := fun i => congrFun h i
    simp [h, hpoint]
  · have hpoint : ∃ i, f (s i) ≠ t i := by
      by_contra hh
      apply h
      funext i
      exact not_not.mp (fun hi => hh ⟨i, hi⟩)
    obtain ⟨i, hi⟩ := hpoint
    rw [ite_eq_right h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

/-- The target polynomial sums the weights of precisely the source tuples whose
images are allowed in the target. -/
theorem weightedValue_pushWeight [DecidableEq W] (Q : Palette k W) (f : V → W) (w : V → ℝ) :
    weightedValue Q (pushWeight f w) =
      ∑ s : Fin k → V, if f ∘ s ∈ Q.tuples then ∏ i, w (s i) else 0 := by
  classical
  simp only [weightedValue, prod_pushWeight]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  simp

/-- A homomorphism cannot decrease the value after weights are pushed forward. -/
theorem Hom.weightedValue_le {P : Palette k V} {Q : Palette k W} (f : Hom P Q)
    {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) :
    weightedValue P w ≤ weightedValue Q (pushWeight f w) := by
  classical
  rw [weightedValue_pushWeight]
  calc
    weightedValue P w = ∑ s ∈ P.tuples,
        if f ∘ s ∈ Q.tuples then ∏ i, w (s i) else 0 := by
      apply Finset.sum_congr rfl
      intro s hs
      simp [f.map_tuple s hs]
    _ ≤ ∑ s : Fin k → V,
        if f ∘ s ∈ Q.tuples then ∏ i, w (s i) else 0 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      intro s _ _
      split
      · exact Finset.prod_nonneg fun i _ => hw (s i)
      · exact le_rfl

end Pushforward
end SingletonTransfer.Palette
