module

public import SingletonTransfer.Palette.CollisionProbabilities
public import SingletonTransfer.Palette.CollisionPairs

/-!
# The total intersection mass of pair collisions

The equality events are indexed by increasing pairs of positions. For a fixed
pair, every other pair either shares one position or uses two outside positions.
The exact moment identities and the corresponding finite counts give the
intersection term in the two-term Bonferroni inequality.
-/

@[expose] public section

namespace SingletonTransfer.Palette

open scoped BigOperators

attribute [local instance] Classical.propDecidable

universe u
variable {k : ℕ} {V : Type u} [Fintype V]

/-- Distinct increasing pairs sharing a position have the third moment as
their intersection probability. -/
theorem pairEqualityIntersectionMass_of_shared {μ : V → ℝ}
    (hμ : IsProbabilityWeight μ) (p q : Fin k × Fin k)
    (hp : p.1 < p.2) (hq : q.1 < q.2) (hne : p ≠ q)
    (hs : p.1 = q.1 ∨ p.1 = q.2 ∨ p.2 = q.1 ∨ p.2 = q.2) :
    pairEqualityIntersectionMass μ p.1 p.2 q.1 q.2 = ∑ x, μ x ^ 3 := by
  rcases p with ⟨i, j⟩
  rcases q with ⟨a, b⟩
  rcases hs with h | h | h | h
  · change i = a at h
    subst a
    have hjb : j ≠ b := by
      intro he
      apply hne
      exact Prod.ext rfl he
    exact pairEqualityIntersectionMass_shared hμ i j b (ne_of_lt hp) (ne_of_lt hq) hjb
  · change i = b at h
    subst b
    calc
      pairEqualityIntersectionMass μ i j a i = pairEqualityIntersectionMass μ i j i a :=
        pairEqualityIntersectionMass_swap_right μ i j a i
      _ = _ := pairEqualityIntersectionMass_shared hμ i j a
        (ne_of_lt hp) (ne_of_gt hq) (ne_of_gt (hq.trans hp))
  · change j = a at h
    subst a
    calc
      pairEqualityIntersectionMass μ i j j b = pairEqualityIntersectionMass μ j i j b :=
        pairEqualityIntersectionMass_swap_left μ i j j b
      _ = _ := pairEqualityIntersectionMass_shared hμ j i b
        (ne_of_gt hp) (ne_of_lt hq) (ne_of_lt (hp.trans hq))
  · change j = b at h
    subst b
    have hia : i ≠ a := by
      intro he
      apply hne
      exact Prod.ext he rfl
    calc
      pairEqualityIntersectionMass μ i j a j = pairEqualityIntersectionMass μ j i a j :=
        pairEqualityIntersectionMass_swap_left μ i j a j
      _ = pairEqualityIntersectionMass μ j i j a :=
        pairEqualityIntersectionMass_swap_right μ j i a j
      _ = _ := pairEqualityIntersectionMass_shared hμ j i a
        (ne_of_gt hp) (ne_of_gt hq) hia

/-- Increasing pairs without a common position have independent collision
events, with intersection probability equal to the square of the second moment. -/
theorem pairEqualityIntersectionMass_of_not_shared {μ : V → ℝ}
    (hμ : IsProbabilityWeight μ) (p q : Fin k × Fin k)
    (hp : p.1 < p.2) (hq : q.1 < q.2)
    (hs : ¬ (p.1 = q.1 ∨ p.1 = q.2 ∨ p.2 = q.1 ∨ p.2 = q.2)) :
    pairEqualityIntersectionMass μ p.1 p.2 q.1 q.2 = (∑ x, μ x ^ 2) ^ 2 := by
  exact pairEqualityIntersectionMass_disjoint hμ p.1 p.2 q.1 q.2
    (ne_of_lt hp) (fun h => hs (Or.inl h)) (fun h => hs (Or.inr (Or.inl h)))
    (fun h => hs (Or.inr (Or.inr (Or.inl h))))
    (fun h => hs (Or.inr (Or.inr (Or.inr h)))) (ne_of_lt hq)

/-- Sum of all intersections with one fixed collision event. Shared endpoints
contribute the third moment; disjoint pairs contribute the squared second moment. -/
theorem pair_intersection_sum_le {μ : V → ℝ} (hμ : IsProbabilityWeight μ)
    (p : Fin k × Fin k) (hp : p ∈ CollisionPairs.pairs k) :
    (∑ q ∈ CollisionPairs.pairs k,
      if p ≠ q then pairEqualityIntersectionMass μ p.1 p.2 q.1 q.2 else 0) ≤
      2 * ((k - 2 : ℕ) : ℝ) * (∑ x, μ x ^ 3) +
        ((k - 2).choose 2 : ℝ) * (∑ x, μ x ^ 2) ^ 2 := by
  classical
  let S₂ := ∑ x, μ x ^ 2
  let S₃ := ∑ x, μ x ^ 3
  have hS₃ : 0 ≤ S₃ := Finset.sum_nonneg fun x _ => pow_nonneg (hμ.1 x) _
  have hzeroA (q : Fin k × Fin k) :
      0 ≤ (if q ∈ CollisionPairs.adjacent p then S₃ else 0) := by
    split
    · exact hS₃
    · exact le_rfl
  have hzeroD (q : Fin k × Fin k) :
      0 ≤ (if q ∈ CollisionPairs.disjointPairs p then S₂ ^ 2 else 0) := by
    split
    · exact sq_nonneg _
    · exact le_rfl
  have hpoint (q : Fin k × Fin k) (hq : q ∈ CollisionPairs.pairs k) :
      (if p ≠ q then pairEqualityIntersectionMass μ p.1 p.2 q.1 q.2 else 0) ≤
        (if q ∈ CollisionPairs.adjacent p then S₃ else 0) +
        (if q ∈ CollisionPairs.disjointPairs p then S₂ ^ 2 else 0) := by
    by_cases hn : p ≠ q
    · by_cases hs : CollisionPairs.shared p q
      · have ha : q ∈ CollisionPairs.adjacent p :=
          CollisionPairs.mem_adjacent.mpr ⟨hq, Ne.symm hn, hs⟩
        have he := pairEqualityIntersectionMass_of_shared hμ p q
          (CollisionPairs.pair_lt hp) (CollisionPairs.pair_lt hq) hn hs
        simp only [ite_eq_left hn, he, ite_eq_left ha]
        exact le_add_of_nonneg_right (hzeroD q)
      · have hd : q ∈ CollisionPairs.disjointPairs p := by
          apply CollisionPairs.mem_disjointPairs.mpr
          exact ⟨hq, fun h => hs (Or.inl h.symm),
            fun h => hs (Or.inr (Or.inr (Or.inl h.symm))),
            fun h => hs (Or.inr (Or.inl h.symm)),
            fun h => hs (Or.inr (Or.inr (Or.inr h.symm)))⟩
        have he := pairEqualityIntersectionMass_of_not_shared hμ p q
          (CollisionPairs.pair_lt hp) (CollisionPairs.pair_lt hq) hs
        simp only [ite_eq_left hn, he, ite_eq_left hd]
        exact le_add_of_nonneg_left (hzeroA q)
    · simp only [ite_eq_right hn]
      exact add_nonneg (hzeroA q) (hzeroD q)
  have hfilterA : (CollisionPairs.pairs k).filter
      (fun q => q ∈ CollisionPairs.adjacent p) = CollisionPairs.adjacent p := by
    ext q
    constructor
    · exact fun h => (Finset.mem_filter.mp h).2
    · intro h
      exact Finset.mem_filter.mpr ⟨(CollisionPairs.mem_adjacent.mp h).1, h⟩
  have hfilterD : (CollisionPairs.pairs k).filter
      (fun q => q ∈ CollisionPairs.disjointPairs p) = CollisionPairs.disjointPairs p := by
    ext q
    constructor
    · exact fun h => (Finset.mem_filter.mp h).2
    · intro h
      exact Finset.mem_filter.mpr ⟨(CollisionPairs.mem_disjointPairs.mp h).1, h⟩
  have hcard : ((CollisionPairs.adjacent p).card : ℝ) ≤ 2 * ((k - 2 : ℕ) : ℝ) := by
    exact_mod_cast CollisionPairs.adjacent_card_le hp
  calc
    (∑ q ∈ CollisionPairs.pairs k,
        if p ≠ q then pairEqualityIntersectionMass μ p.1 p.2 q.1 q.2 else 0) ≤
        ∑ q ∈ CollisionPairs.pairs k,
          ((if q ∈ CollisionPairs.adjacent p then S₃ else 0) +
          (if q ∈ CollisionPairs.disjointPairs p then S₂ ^ 2 else 0)) :=
      Finset.sum_le_sum hpoint
    _ = ((CollisionPairs.adjacent p).card : ℝ) * S₃ +
        ((CollisionPairs.disjointPairs p).card : ℝ) * S₂ ^ 2 := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter,
        hfilterA, hfilterD]
      simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 * ((k - 2 : ℕ) : ℝ) * S₃ + ((k - 2).choose 2 : ℝ) * S₂ ^ 2 := by
      rw [CollisionPairs.disjointPairs_card hp]
      exact add_le_add (mul_le_mul_of_nonneg_right hcard hS₃) le_rfl

end SingletonTransfer.Palette
