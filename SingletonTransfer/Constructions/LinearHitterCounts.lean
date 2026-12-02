module

public import SingletonTransfer.Density.FiniteSamplingMoments

/-! Collision counts and their removal in a sampled transversal relation. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.LinearBoxHitter

open Finset SamplingProbability
open scoped BigOperators
universe u v w

variable {I : Type u} {J : Type v} {V : Type w}
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype V] [DecidableEq V]

def agreement (x y : J → V) : Finset J := univ.filter (fun j => x j = y j)

def conflictPairs (x : I → J → V) : Finset (I × I) :=
  univ.filter (fun p => p.1 ≠ p.2 ∧ 2 ≤ (agreement (x p.1) (x p.2)).card)

def survivingIndices (x : I → J → V) : Finset I :=
  univ \ (conflictPairs x).image Prod.fst

omit [Fintype I] [Fintype J] [Fintype V] [DecidableEq I] [DecidableEq J]
  [DecidableEq V] in
def transpose : (I → J → V) ≃ (J → I → V) where
  toFun x j i := x i j
  invFun x i j := x j i
  left_inv _ := rfl
  right_inv _ := rfl

theorem finiteProb_double_collision [Nonempty V] {i l : I} (hil : i ≠ l)
    {j k : J} (hjk : j ≠ k) :
    finiteProb (fun x : I → J → V => x i j = x l j ∧ x i k = x l k) =
      1 / (Fintype.card V : ℝ) ^ 2 := by
  have he := finiteProb_equiv (transpose (I := I) (J := J) (V := V))
    (fun y => y j i = y j l ∧ y k i = y k l)
  change finiteProb (fun x : I → J → V => x i j = x l j ∧ x i k = x l k) = _ at he
  rw [he, finiteProb_pair_events hjk
    (fun z : I → V => z i = z l) (fun z : I → V => z i = z l),
    finiteProb_collision hil]
  ring

theorem finiteProb_conflict_pair [Nonempty V] (i l : I) :
    finiteProb (fun x : I → J → V => (i,l) ∈ conflictPairs x) ≤
      (Fintype.card J : ℝ) ^ 2 / (Fintype.card V : ℝ) ^ 2 := by
  classical
  let P : (J × J) → (I → J → V) → Prop := fun p x =>
    p.1 ≠ p.2 ∧ x i p.1 = x l p.1 ∧ x i p.2 = x l p.2
  by_cases hil : i = l
  · subst l
    simp only [conflictPairs, mem_filter, mem_univ, ne_eq, not_true_eq_false,
      false_and, and_false, finiteProb, filter_false, card_empty, Nat.cast_zero, zero_div]
    positivity
  have hsub : finiteProb (fun x : I → J → V => (i,l) ∈ conflictPairs x) ≤
      finiteProb (fun x => ∃ p, P p x) := by
    apply finiteProb_mono
    intro x hx
    obtain ⟨j, hj, k, hk, hjk⟩ := one_lt_card.mp
      (show 1 < (agreement (x i) (x l)).card from (mem_filter.mp hx).2.2)
    exact ⟨(j,k), hjk, (mem_filter.mp hj).2, (mem_filter.mp hk).2⟩
  have hP : ∀ p, finiteProb (P p) ≤ 1 / (Fintype.card V : ℝ)^2 := by
    rintro ⟨j,k⟩
    by_cases hjk : j = k
    · subst k
      simp only [P, ne_eq, not_true_eq_false, false_and, finiteProb, filter_false,
        card_empty, Nat.cast_zero, zero_div]
      positivity
    · have hm := finiteProb_mono (P := P (j,k))
        (Q := fun x : I → J → V => x i j = x l j ∧ x i k = x l k)
        (fun _ h => h.2)
      exact hm.trans (le_of_eq (finiteProb_double_collision hil hjk))
  calc
    _ ≤ finiteProb (fun x => ∃ p, P p x) := hsub
    _ ≤ ∑ p, finiteProb (P p) := finiteProb_exists_le P
    _ ≤ ∑ _p : J × J, (1 / (Fintype.card V : ℝ)^2) := sum_le_sum (fun p _ => hP p)
    _ = _ := by
      simp only [sum_const, card_univ, nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul]
      ring

theorem finiteMean_conflicts_le [Nonempty V] :
    finiteMean (fun x : I → J → V => ((conflictPairs x).card : ℝ)) ≤
      (Fintype.card I : ℝ)^2 * (Fintype.card J : ℝ)^2 /
        (Fintype.card V : ℝ)^2 := by
  have he := finiteMean_count (fun p : I × I =>
    fun x : I → J → V => p ∈ conflictPairs x)
  have hf : ∀ x : I → J → V,
      univ.filter (fun p => p ∈ conflictPairs x) = conflictPairs x := by
    intro x
    ext p
    simp
  simp only [hf] at he
  rw [he]
  calc
    _ ≤ ∑ _p : I × I,
        (Fintype.card J : ℝ)^2 / (Fintype.card V : ℝ)^2 :=
      sum_le_sum (fun p _ => finiteProb_conflict_pair p.1 p.2)
    _ = _ := by simp [Fintype.card_prod, nsmul_eq_mul, pow_two, mul_div_assoc, mul_assoc]

theorem finiteProb_many_conflicts [Nonempty V] {t : ℝ} (ht : 0 < t) :
    finiteProb (fun x : I → J → V => t ≤ ((conflictPairs x).card : ℝ)) ≤
      ((Fintype.card I : ℝ)^2 * (Fintype.card J : ℝ)^2 /
        (Fintype.card V : ℝ)^2) / t := by
  exact (finiteProb_ge_le_mean_div (fun _ => Nat.cast_nonneg _) ht).trans
    (div_le_div_of_nonneg_right finiteMean_conflicts_le ht.le)

omit [Fintype V] [DecidableEq J] in
theorem surviving_agreement_le_one (x : I → J → V)
    {i l : I} (hi : i ∈ survivingIndices x) (_hl : l ∈ survivingIndices x)
    (hil : i ≠ l) : (agreement (x i) (x l)).card ≤ 1 := by
  by_contra hn
  have hp : (i,l) ∈ conflictPairs x := mem_filter.mpr
    ⟨mem_univ _, hil, by change 2 ≤ (agreement (x i) (x l)).card; omega⟩
  exact (mem_sdiff.mp hi).2 (mem_image.mpr ⟨(i,l), hp, rfl⟩)

omit [Fintype V] [DecidableEq J] in
theorem exists_surviving_hit (x : I → J → V) (B : Finset (J → V))
    (h : (conflictPairs x).card < (univ.filter (fun i => x i ∈ B)).card) :
    ∃ i ∈ survivingIndices x, x i ∈ B := by
  classical
  by_contra hn
  have hsub : univ.filter (fun i => x i ∈ B) ⊆ (conflictPairs x).image Prod.fst := by
    intro i hi
    by_contra hni
    exact hn ⟨i, mem_sdiff.mpr ⟨mem_univ _, hni⟩, (mem_filter.mp hi).2⟩
  exact (not_le_of_gt h) ((card_le_card hsub).trans (card_image_le))

end SingletonTransfer.LinearBoxHitter
