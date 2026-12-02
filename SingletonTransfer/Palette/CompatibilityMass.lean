module

public import SingletonTransfer.Palette.Compatibility
public import SingletonTransfer.Palette.ConditionalSampling

/-!
# Missing mass of the coordinate compatibility relation

Failure to complete two prescribed colors in two positions is contained in
the failure event after fixing the first color. A union bound over ordered
distinct positions gives the exact `(k-1)` conditional-degree coefficient.
-/

@[expose] public section

namespace SingletonTransfer.Palette

open scoped BigOperators
open WeightedKernel

attribute [local instance] Classical.propDecidable

universe u v
variable {k : ℕ} {V : Type u} {U : Type v} [Fintype V]

/-- The colors that cannot complete one prescribed pair of positions account
for at most the failure mass of the fixed-coordinate experiment. -/
theorem missing_completion_mass_le {P : Palette k V} {E : Palette k U}
    (f : Hom P E) {μ : V → ℝ} (hμ : IsProbabilityWeight μ)
    (s t : Fin k) (hst : s ≠ t) (x : V) :
    (∑ y, if ∃ a ∈ E.tuples, a s = f x ∧ a t = f y then 0 else μ y) ≤
      1 - conditionalDegree P μ s x := by
  classical
  let B : V → ℝ := fun y =>
    if ∃ a ∈ E.tuples, a s = f x ∧ a t = f y then 0 else 1
  have heval : (∑ a, fixedWeight μ s x a * B (a t)) =
      ∑ y, if ∃ a ∈ E.tuples, a s = f x ∧ a t = f y then 0 else μ y := by
    simpa [B, mean, hst.symm, mul_ite] using
      sum_fixedWeight_mul_eval hμ s t x B
  calc
    _ = ∑ a, fixedWeight μ s x a * B (a t) := heval.symm
    _ ≤ ∑ a, fixedWeight μ s x a * (if a ∈ P.tuples then 0 else 1) := by
      apply Finset.sum_le_sum
      intro a _
      by_cases hp : a ∈ P.tuples
      · by_cases hs : a s = x
        · have he : ∃ b ∈ E.tuples, b s = f x ∧ b t = f (a t) :=
            ⟨f ∘ a, f.map_tuple a hp, by simp only [Function.comp_apply, hs], rfl⟩
          simp [B, he, hp]
        · rw [fixedWeight_eq_zero hs]
          simp
      · have hB : B (a t) ≤ 1 := by
          dsimp [B]
          split <;> norm_num
        simp only [ite_eq_right hp, mul_one]
        exact mul_le_of_le_one_right (fixedWeight_nonneg hμ.1 s x a) hB
    _ = 1 - conditionalDegree P μ s x := by
      rw [sum_fixedWeight_mul_not_mem hμ P.tuples s x,
        fixedSuccess_tuples_eq_conditionalDegree]

/-- The union bound over ordered pairs of distinct positions. -/
theorem compatibility_missing_mass_le {P : Palette k V} {E : Palette k U}
    (f : Hom P E) {μ : V → ℝ} (hμ : IsProbabilityWeight μ) (x : V) :
    (∑ y, if Compatible E (f x) (f y) then 0 else μ y) ≤
      ((k - 1 : ℕ) : ℝ) * ∑ s, (1 - conditionalDegree P μ s x) := by
  classical
  let B : Fin k → Fin k → V → ℝ := fun s t y =>
    if ∃ a ∈ E.tuples, a s = f x ∧ a t = f y then 0 else μ y
  have hB0 (s t : Fin k) (y : V) : 0 ≤ B s t y := by
    dsimp [B]
    split
    · exact le_rfl
    · exact hμ.1 y
  have hpoint (y : V) : (if Compatible E (f x) (f y) then 0 else μ y) ≤
      ∑ s, ∑ t ∈ Finset.univ.erase s, B s t y := by
    by_cases hc : Compatible E (f x) (f y)
    · simp only [ite_eq_left hc]
      exact Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun t _ => hB0 s t y
    · rw [ite_eq_right hc]
      have hf : ∃ s t : Fin k, s ≠ t ∧
          ¬ ∃ a ∈ E.tuples, a s = f x ∧ a t = f y := by
        by_contra hn
        apply hc
        intro s t hst
        by_contra he
        exact hn ⟨s, t, hst, he⟩
      obtain ⟨s, t, hst, he⟩ := hf
      calc
        μ y = B s t y := by simp [B, he]
        _ ≤ ∑ t' ∈ Finset.univ.erase s, B s t' y :=
          Finset.single_le_sum (fun t' _ => hB0 s t' y) (by simp [hst.symm])
        _ ≤ ∑ s', ∑ t' ∈ Finset.univ.erase s', B s' t' y :=
          Finset.single_le_sum
            (fun s' _ => Finset.sum_nonneg fun t' _ => hB0 s' t' y)
            (Finset.mem_univ s)
  calc
    _ ≤ ∑ y, ∑ s, ∑ t ∈ Finset.univ.erase s, B s t y :=
      Finset.sum_le_sum fun y _ => hpoint y
    _ = ∑ s, ∑ t ∈ Finset.univ.erase s, ∑ y, B s t y := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro s _
      rw [Finset.sum_comm]
    _ ≤ ∑ s, ∑ _t ∈ Finset.univ.erase s, (1 - conditionalDegree P μ s x) := by
      apply Finset.sum_le_sum
      intro s _
      apply Finset.sum_le_sum
      intro t ht
      exact missing_completion_mass_le f hμ s t (Finset.mem_erase.mp ht).1.symm x
    _ = ((k - 1 : ℕ) : ℝ) * ∑ s, (1 - conditionalDegree P μ s x) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      have hcard (s : Fin k) : (Finset.univ.erase s).card = k - 1 := by simp
      simp_rw [hcard]
      rw [Finset.mul_sum]

/-- Stationarity gives the exact missing-row estimate at every positive
optimal color. The ambient relation may use additional completion colors. -/
theorem compatibility_missing_mass_le_of_optimal {P : Palette k V} {E : Palette k U}
    (f : Hom P E) {μ : V → ℝ} (hμ : IsProbabilityWeight μ)
    (hopt : weightedValue P μ = lagrangian P) {x : V} (hx : 0 < μ x) :
    (∑ y, if Compatible E (f x) (f y) then 0 else μ y) ≤
      (k : ℝ) * ((k - 1 : ℕ) : ℝ) * (1 - lagrangian P) := by
  have hsum : (∑ s, (1 - conditionalDegree P μ s x)) =
      (k : ℝ) - totalDegree P μ x := by
    simp [Finset.sum_sub_distrib, totalDegree]
  calc
    _ ≤ ((k - 1 : ℕ) : ℝ) * ∑ s, (1 - conditionalDegree P μ s x) :=
      compatibility_missing_mass_le f hμ x
    _ = ((k - 1 : ℕ) : ℝ) * ((k : ℝ) - (k : ℝ) * lagrangian P) := by
      rw [hsum, totalDegree_eq_mul_lagrangian P hμ hopt hx]
    _ = (k : ℝ) * ((k - 1 : ℕ) : ℝ) * (1 - lagrangian P) := by ring

end SingletonTransfer.Palette
