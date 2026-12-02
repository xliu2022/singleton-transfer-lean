module

public import SingletonTransfer.Palette.Collision
public import SingletonTransfer.Palette.CollisionIntersections
public import SingletonTransfer.Weighted.Bonferroni

/-!
# Collision moments of rainbow palettes

The actual product experiment gives the two-term collision bound with the
coefficients binomial(k,2), 3 binomial(k,3), and 3 binomial(k,4).
-/

@[expose] public section

namespace SingletonTransfer.Palette

open scoped BigOperators

attribute [local instance] Classical.propDecidable

universe v
variable {k : ℕ} {V : Type v} [Fintype V]

omit [Fintype V] in
theorem exists_ordered_collision_iff (t : Fin k → V) :
    (∃ p ∈ CollisionPairs.pairs k, t p.1 = t p.2) ↔ ¬ Function.Injective t := by
  constructor
  · rintro ⟨p, hp, he⟩ hinj
    exact (ne_of_lt (CollisionPairs.pair_lt hp)) (hinj he)
  · intro hn
    obtain ⟨i, j, he, hne⟩ := Function.not_injective_iff.mp hn
    rcases lt_or_gt_of_ne hne with hij | hji
    · exact ⟨(i, j), by simpa using hij, he⟩
    · exact ⟨(j, i), by simpa using hji, he.symm⟩

/-- A rainbow tuple and a color collision are disjoint outcomes. -/
theorem weightedValue_add_collisionMass_le_one (P : Palette k V) (hP : P.Rainbow)
    {μ : V → ℝ} (hμ : IsProbabilityWeight μ) :
    weightedValue P μ + collisionMass (k := k) Set.univ μ ≤ 1 := by
  classical
  let w (t : Fin k → V) := ∏ i, μ (t i)
  let E (t : Fin k → V) :=
    ∃ i j : Fin k, i ≠ j ∧ t i = t j ∧ t i ∈ (Set.univ : Set V)
  have hw (t : Fin k → V) : 0 ≤ w t := Finset.prod_nonneg fun i _ => hμ.1 (t i)
  have hpoint (t : Fin k → V) :
      (if t ∈ P.tuples then w t else 0) + (if E t then w t else 0) ≤ w t := by
    by_cases ht : t ∈ P.tuples
    · have hn : ¬ E t := by
        rintro ⟨i, j, hne, he, _⟩
        exact hne (hP t ht he)
      simp [ht, hn]
    · simp only [ite_eq_right ht, zero_add]
      split
      · exact le_rfl
      · exact hw t
  have hallowed : (∑ t, if t ∈ P.tuples then w t else 0) = weightedValue P μ := by
    rw [← Finset.sum_filter]
    have hs : Finset.univ.filter (fun t => t ∈ P.tuples) = P.tuples := by
      ext t
      simp
    rw [hs]
    rfl
  have htotal : (∑ t : Fin k → V, w t) = 1 := by
    dsimp [w]
    rw [← Fintype.prod_sum]
    simp [hμ.2]
  have h := Finset.sum_le_sum (fun t (_ : t ∈ Finset.univ) => hpoint t)
  rw [Finset.sum_add_distrib, hallowed, htotal] at h
  simpa only [E, w, collisionMass, Set.mem_univ, and_true] using h

/-- The first two Bonferroni terms, evaluated for actual iid color collisions. -/
theorem collisionMass_ge_two_moments {μ : V → ℝ} (hμ : IsProbabilityWeight μ) :
    (k.choose 2 : ℝ) * (∑ x, μ x ^ 2) -
      3 * (k.choose 3 : ℝ) * (∑ x, μ x ^ 3) -
      3 * (k.choose 4 : ℝ) * (∑ x, μ x ^ 2) ^ 2 ≤
      collisionMass (k := k) Set.univ μ := by
  classical
  have hbon := WeightedKernel.twoTerm_bonferroni (CollisionPairs.pairs k)
    (fun t : Fin k → V => ∏ i, μ (t i))
    (fun t => Finset.prod_nonneg fun i _ => hμ.1 (t i))
    (fun p t => t p.1 = t p.2)
  have hfirst :
      (∑ p ∈ CollisionPairs.pairs k,
        ∑ t : Fin k → V, if t p.1 = t p.2 then ∏ i, μ (t i) else 0) =
      (k.choose 2 : ℝ) * (∑ x, μ x ^ 2) := by
    calc
      _ = ∑ _p ∈ CollisionPairs.pairs k, ∑ x, μ x ^ 2 := by
        apply Finset.sum_congr rfl
        intro p hp
        exact pairEqualityMass_eq hμ p.1 p.2 (ne_of_lt (CollisionPairs.pair_lt hp))
      _ = _ := by simp [CollisionPairs.pairs_card]
  have hpair (p q : Fin k × Fin k) :
      (∑ t : Fin k → V,
        if p ≠ q ∧ t p.1 = t p.2 ∧ t q.1 = t q.2 then ∏ i, μ (t i) else 0) =
      if p ≠ q then pairEqualityIntersectionMass μ p.1 p.2 q.1 q.2 else 0 := by
    by_cases hpq : p ≠ q <;> simp [hpq, pairEqualityIntersectionMass]
  have hsecond := Finset.sum_le_sum
    (fun p (hp : p ∈ CollisionPairs.pairs k) => pair_intersection_sum_le hμ p hp)
  simp only [Finset.sum_const, nsmul_eq_mul, CollisionPairs.pairs_card] at hsecond
  have hevent (t : Fin k → V) :
      (∃ p ∈ CollisionPairs.pairs k, t p.1 = t p.2) ↔
      ∃ i j : Fin k, i ≠ j ∧ t i = t j ∧ t i ∈ (Set.univ : Set V) := by
    rw [exists_ordered_collision_iff, Function.not_injective_iff]
    constructor
    · rintro ⟨i, j, he, hne⟩
      exact ⟨i, j, hne, he, Set.mem_univ _⟩
    · rintro ⟨i, j, hne, he, _⟩
      exact ⟨i, j, he, hne⟩
  rw [hfirst] at hbon
  simp_rw [hpair, hevent] at hbon
  have hc3 : (k.choose 2 : ℝ) * ((k - 2 : ℕ) : ℝ) = 3 * (k.choose 3 : ℝ) := by
    exact_mod_cast CollisionPairs.choose_two_mul_pred k
  have hc4 : (k.choose 2 : ℝ) * ((k - 2).choose 2 : ℝ) = 6 * (k.choose 4 : ℝ) := by
    exact_mod_cast CollisionPairs.choose_two_mul_choose_pred_two k
  have hc3' := congrArg (fun a : ℝ => a * (∑ x, μ x ^ 3)) hc3
  have hc4' := congrArg (fun a : ℝ => a * (∑ x, μ x ^ 2) ^ 2) hc4
  simp only [collisionMass, Set.mem_univ, and_true]
  simp only [Set.mem_univ, and_true] at hbon
  nlinarith only [hbon, hsecond, hc3', hc4']

/-- The manuscript's exact collision-moment upper bound for a rainbow palette. -/
theorem weightedValue_le_collision_moments (P : Palette k V) (hP : P.Rainbow)
    {μ : V → ℝ} (hμ : IsProbabilityWeight μ) :
    weightedValue P μ ≤ 1 - (k.choose 2 : ℝ) * (∑ x, μ x ^ 2) +
      3 * (k.choose 3 : ℝ) * (∑ x, μ x ^ 3) +
      3 * (k.choose 4 : ℝ) * (∑ x, μ x ^ 2) ^ 2 := by
  have hdisjoint := weightedValue_add_collisionMass_le_one P hP hμ
  have hcollision := collisionMass_ge_two_moments (k := k) hμ
  linarith

end SingletonTransfer.Palette
