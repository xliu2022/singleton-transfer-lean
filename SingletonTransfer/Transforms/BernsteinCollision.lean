module

public import SingletonTransfer.Constructions.RootCapacity
public import SingletonTransfer.Palette.SharpCollision
public import SingletonTransfer.Weighted.FixedSampling

/-!
# The sharp collision lower bound for the Bernstein polynomial

The polynomial is the probability that equal root weights produce no repeated
root. Each unordered pair of positions repeats a root with probability `s²/q`.
The finite union bound therefore has the exact coefficient `choose(k,2)`.
-/

@[expose] public section

namespace SingletonTransfer

open scoped BigOperators

attribute [local instance] Classical.propDecidable

namespace Palette

universe u
variable {k : ℕ} {V : Type u} [Fintype V]

/-- Equality in two distinct positions has precisely the second moment of
the allowed collision colors. -/
theorem pairCollisionMass_eq_secondMoment (A : Set V) {w : V → ℝ}
    (hw : IsProbabilityWeight w) (i j : Fin k) (hij : i ≠ j) :
    pairCollisionMass A w i j = ∑ v, if v ∈ A then w v ^ 2 else 0 := by
  classical
  rw [pairCollisionMass_eq A w i j hij.symm]
  calc
    _ = ∑ r : {a : Fin k // a ≠ i} → V,
        (∏ a, w (r a)) * (if r ⟨j, hij.symm⟩ ∈ A then w (r ⟨j, hij.symm⟩) else 0) := by
      apply Finset.sum_congr rfl
      intro r _
      by_cases hr : r ⟨j, hij.symm⟩ ∈ A <;> simp [hr, mul_comm]
    _ = WeightedKernel.mean w (fun v => if v ∈ A then w v else 0) :=
      WeightedKernel.sum_independent_mul_eval (I := {a : Fin k // a ≠ i}) hw ⟨j, hij.symm⟩
        (fun v => if v ∈ A then w v else 0)
    _ = _ := by simp [WeightedKernel.mean, mul_ite, pow_two]

/-- The union bound charges only the squared weights of colors whose
repetitions are forbidden. -/
theorem collisionMass_le_choose_secondMoment (A : Set V) {w : V → ℝ}
    (hw : IsProbabilityWeight w) :
    collisionMass (k := k) A w ≤
      (k.choose 2 : ℝ) * ∑ v, if v ∈ A then w v ^ 2 else 0 := by
  classical
  let pairs : Finset (Fin k × Fin k) :=
    (Finset.univ ×ˢ Finset.univ).filter (fun p => p.1 < p.2)
  have hcard : pairs.card = k.choose 2 := by
    simpa [pairs] using (Finset.card_product_filter_lt (s := Finset.univ (α := Fin k)))
  let b (t : Fin k → V) (p : Fin k × Fin k) : ℝ :=
    if t p.1 = t p.2 ∧ t p.1 ∈ A then ∏ a, w (t a) else 0
  have hb (t : Fin k → V) (p : Fin k × Fin k) : 0 ≤ b t p := by
    dsimp [b]
    split
    · exact Finset.prod_nonneg fun a _ => hw.1 (t a)
    · exact le_rfl
  have hunion : collisionMass (k := k) A w ≤
      ∑ t : Fin k → V, ∑ p ∈ pairs, b t p := by
    apply Finset.sum_le_sum
    intro t _
    change (if ∃ i j : Fin k, i ≠ j ∧ t i = t j ∧ t i ∈ A
      then ∏ a, w (t a) else 0) ≤ _
    split
    · rename_i hevent
      obtain ⟨i, j, hij, he, hA⟩ := hevent
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hp : (i, j) ∈ pairs := by simp [pairs, hlt]
        have hs := Finset.single_le_sum (fun p _ => hb t p) hp
        have heq : b t (i, j) = ∏ a, w (t a) := ite_eq_left ⟨he, hA⟩
        rw [heq] at hs
        exact hs
      · have hp : (j, i) ∈ pairs := by simp [pairs, hgt]
        have hs := Finset.single_le_sum (fun p _ => hb t p) hp
        have hA' : t j ∈ A := he ▸ hA
        have heq : b t (j, i) = ∏ a, w (t a) := ite_eq_left ⟨he.symm, hA'⟩
        rw [heq] at hs
        exact hs
    · exact Finset.sum_nonneg fun p _ => hb t p
  calc
    collisionMass (k := k) A w ≤ ∑ t : Fin k → V, ∑ p ∈ pairs, b t p := hunion
    _ = ∑ p ∈ pairs, ∑ t : Fin k → V, b t p := Finset.sum_comm
    _ = ∑ _p ∈ pairs, ∑ v, if v ∈ A then w v ^ 2 else 0 := by
      apply Finset.sum_congr rfl
      intro p hp
      have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      exact pairCollisionMass_eq_secondMoment A hw p.1 p.2 (ne_of_lt hlt)
    _ = (k.choose 2 : ℝ) * ∑ v, if v ∈ A then w v ^ 2 else 0 := by simp [hcard]

private theorem root_collision_iff_not_distinct {q : ℕ} (t : Fin k → Unit ⊕ Fin q) :
    (∃ i j : Fin k, i ≠ j ∧ t i = t j ∧ t i ∈ Set.range Sum.inr) ↔
      ¬ DistinctRoots t := by
  constructor
  · rintro ⟨i, j, hij, he, r, hr⟩ hd
    exact hij (hd i j r hr.symm (he.symm.trans hr.symm))
  · intro hn
    by_contra he
    apply hn
    intro i j r hi hj
    by_contra hij
    exact he ⟨i, j, hij, hi.trans hj.symm, r, hi.symm⟩

/-- For a complete data palette, root collisions form exactly the complement
of its root extension in the independent tuple experiment. -/
theorem complete_rootExtension_add_collisionMass {q : ℕ}
    {w : Unit ⊕ Fin q → ℝ} (hw : IsProbabilityWeight w) :
    weightedValue ((complete k Unit).rootExtension q) w +
      collisionMass (k := k) (Set.range Sum.inr) w = 1 := by
  classical
  have ht : ((complete k Unit).rootExtension q).tuples =
      Finset.univ.filter DistinctRoots := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_complete_rootExtension_iff]
  rw [weightedValue, ht, Finset.sum_filter, collisionMass, ← Finset.sum_add_distrib]
  calc
    _ = ∑ t : Fin k → Unit ⊕ Fin q, ∏ i, w (t i) := by
      apply Finset.sum_congr rfl
      intro t _
      simp only [root_collision_iff_not_distinct]
      by_cases hd : DistinctRoots t <;> simp [hd]
    _ = 1 := sum_independent_assignment_weight hw

end Palette

/-- The manuscript's root-collision estimate, with its exact binomial
coefficient, holds for every positive number of roots and every arity. -/
theorem bernstein_ge_one_sub_collision (q k : ℕ) (hq : 0 < q) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    1 - (k.choose 2 : ℝ) * s ^ 2 / (q : ℝ) ≤ bernstein q k s := by
  classical
  let w := Palette.rootWeight q s (fun _ : Unit => (1 : ℝ))
  have hwUnit : Palette.IsProbabilityWeight (fun _ : Unit => (1 : ℝ)) := by
    constructor
    · intro v
      norm_num
    · simp
  have hw : Palette.IsProbabilityWeight w :=
    Palette.isProbabilityWeight_rootWeight q hq hs hwUnit
  have hvalue : Palette.weightedValue ((Palette.complete k Unit).rootExtension q) w =
      bernstein q k s := by
    simpa only [w, Palette.weightedValue_complete_eq_one hwUnit, phiObjective,
      sub_self, zero_mul, sub_zero] using
      Palette.weightedValue_rootExtension_rootWeight (Palette.complete k Unit) q s hwUnit
  have hcollision := Palette.collisionMass_le_choose_secondMoment
    (k := k) (Set.range Sum.inr) hw
  conv at hcollision =>
    rhs
    simp [Fintype.sum_sum_type, w, Palette.rootWeight, Set.mem_range]
  have hsecond : (q : ℝ) * (s / (q : ℝ)) ^ 2 = s ^ 2 / (q : ℝ) := by
    have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
    field_simp
  rw [hsecond] at hcollision
  have htotal := Palette.complete_rootExtension_add_collisionMass (k := k) hw
  rw [hvalue] at htotal
  calc
    1 - (k.choose 2 : ℝ) * s ^ 2 / (q : ℝ) =
        1 - (k.choose 2 : ℝ) * (s ^ 2 / (q : ℝ)) := by ring
    _ ≤ 1 - Palette.collisionMass (k := k) (Set.range Sum.inr) w :=
      sub_le_sub_left hcollision 1
    _ = bernstein q k s := by linarith only [htotal]

end SingletonTransfer
