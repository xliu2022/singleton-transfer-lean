module

public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Fin.Basic
public import Mathlib.Tactic.NormNum

/-!
# Pairs of collision events

An unordered pair of positions is represented by its increasing ordering.
For each such pair, adjacent pairs have one endpoint outside it, whereas
disjoint pairs are exactly the pairs in its complement.
-/

@[expose] public section

namespace SingletonTransfer.CollisionPairs

def pairs (k : ℕ) : Finset (Fin k × Fin k) :=
  (Finset.univ ×ˢ Finset.univ).filter (fun p => p.1 < p.2)

def outside {k : ℕ} (p : Fin k × Fin k) : Finset (Fin k) :=
  (Finset.univ.erase p.1).erase p.2

def shared {k : ℕ} (p q : Fin k × Fin k) : Prop :=
  p.1 = q.1 ∨ p.1 = q.2 ∨ p.2 = q.1 ∨ p.2 = q.2

noncomputable def adjacent {k : ℕ} (p : Fin k × Fin k) : Finset (Fin k × Fin k) := by
  classical
  exact (pairs k).filter (fun q => q ≠ p ∧ shared p q)

def disjointPairs {k : ℕ} (p : Fin k × Fin k) : Finset (Fin k × Fin k) :=
  (pairs k).filter (fun q =>
    q.1 ≠ p.1 ∧ q.1 ≠ p.2 ∧ q.2 ≠ p.1 ∧ q.2 ≠ p.2)

@[simp] theorem mem_pairs {k : ℕ} {p : Fin k × Fin k} :
    p ∈ pairs k ↔ p.1 < p.2 := by
  simp [pairs]

theorem pair_lt {k : ℕ} {p : Fin k × Fin k} (hp : p ∈ pairs k) : p.1 < p.2 :=
  mem_pairs.mp hp

@[simp] theorem mem_outside {k : ℕ} {p : Fin k × Fin k} {x : Fin k} :
    x ∈ outside p ↔ x ≠ p.1 ∧ x ≠ p.2 := by
  simp [outside, and_comm]

@[simp] theorem mem_adjacent {k : ℕ} {p q : Fin k × Fin k} :
    q ∈ adjacent p ↔ q ∈ pairs k ∧ q ≠ p ∧ shared p q := by
  classical
  simp [adjacent]

@[simp] theorem mem_disjointPairs {k : ℕ} {p q : Fin k × Fin k} :
    q ∈ disjointPairs p ↔ q ∈ pairs k ∧
      q.1 ≠ p.1 ∧ q.1 ≠ p.2 ∧ q.2 ≠ p.1 ∧ q.2 ≠ p.2 := by
  simp [disjointPairs]

theorem not_shared_iff {k : ℕ} {p q : Fin k × Fin k} :
    ¬ shared p q ↔ q.1 ≠ p.1 ∧ q.1 ≠ p.2 ∧ q.2 ≠ p.1 ∧ q.2 ≠ p.2 := by
  simp only [shared, not_or]
  constructor
  · rintro ⟨h₁₁, h₁₂, h₂₁, h₂₂⟩
    exact ⟨Ne.symm h₁₁, Ne.symm h₂₁, Ne.symm h₁₂, Ne.symm h₂₂⟩
  · rintro ⟨h₁₁, h₂₁, h₁₂, h₂₂⟩
    exact ⟨Ne.symm h₁₁, Ne.symm h₁₂, Ne.symm h₂₁, Ne.symm h₂₂⟩

theorem mem_disjointPairs_iff_not_shared {k : ℕ} {p q : Fin k × Fin k} :
    q ∈ disjointPairs p ↔ q ∈ pairs k ∧ ¬ shared p q := by
  rw [mem_disjointPairs, not_shared_iff]

theorem adjacent_disjoint_disjointPairs {k : ℕ} (p : Fin k × Fin k) :
    Disjoint (adjacent p) (disjointPairs p) := by
  apply Finset.disjoint_left.mpr
  intro q ha hd
  exact (mem_disjointPairs_iff_not_shared.mp hd).2 (mem_adjacent.mp ha).2.2

theorem adjacent_union_disjointPairs {k : ℕ} (p : Fin k × Fin k) :
    adjacent p ∪ disjointPairs p = (pairs k).erase p := by
  classical
  ext q
  rw [Finset.mem_union, mem_adjacent, mem_disjointPairs_iff_not_shared, Finset.mem_erase]
  constructor
  · rintro (⟨hq, hne, _⟩ | ⟨hq, hn⟩)
    · exact ⟨hne, hq⟩
    · refine ⟨?_, hq⟩
      intro he
      subst q
      exact hn (Or.inl rfl)
  · rintro ⟨hne, hq⟩
    by_cases hs : shared p q
    · exact Or.inl ⟨hq, hne, hs⟩
    · exact Or.inr ⟨hq, hs⟩

theorem pairs_card (k : ℕ) : (pairs k).card = k.choose 2 := by
  simpa [pairs] using (Finset.card_product_filter_lt (s := Finset.univ (α := Fin k)))

theorem outside_card {k : ℕ} {p : Fin k × Fin k} (hp : p ∈ pairs k) :
    (outside p).card = k - 2 := by
  have hne : p.2 ≠ p.1 := ne_of_gt (pair_lt hp)
  unfold outside
  rw [Finset.card_erase_of_mem (by simp [hne]),
    Finset.card_erase_of_mem (Finset.mem_univ p.1), Finset.card_univ, Fintype.card_fin]
  omega

theorem adjacent_card_le {k : ℕ} {p : Fin k × Fin k} (hp : p ∈ pairs k) :
    (adjacent p).card ≤ 2 * (k - 2) := by
  classical
  let f₁ (x : Fin k) : Fin k × Fin k := (min p.1 x, max p.1 x)
  let f₂ (x : Fin k) : Fin k × Fin k := (min p.2 x, max p.2 x)
  have hporder := pair_lt hp
  have hsubset : adjacent p ⊆ (outside p).image f₁ ∪ (outside p).image f₂ := by
    intro q hq
    obtain ⟨hqpair, hqp, hshared⟩ := mem_adjacent.mp hq
    have hqorder := pair_lt hqpair
    rcases hshared with h₁₁ | h₁₂ | h₂₁ | h₂₂
    · have ho : q.2 ∈ outside p := mem_outside.mpr ⟨by omega, by
        intro he
        exact hqp (Prod.ext h₁₁.symm he)⟩
      apply Finset.mem_union_left
      apply Finset.mem_image.mpr
      refine ⟨q.2, ho, ?_⟩
      simp [f₁, h₁₁, min_eq_left hqorder.le, max_eq_right hqorder.le]
    · have ho : q.1 ∈ outside p := mem_outside.mpr ⟨by omega, by omega⟩
      apply Finset.mem_union_left
      apply Finset.mem_image.mpr
      refine ⟨q.1, ho, ?_⟩
      simp [f₁, h₁₂, min_eq_right hqorder.le, max_eq_left hqorder.le]
    · have ho : q.2 ∈ outside p := mem_outside.mpr ⟨by omega, by omega⟩
      apply Finset.mem_union_right
      apply Finset.mem_image.mpr
      refine ⟨q.2, ho, ?_⟩
      simp [f₂, h₂₁, min_eq_left hqorder.le, max_eq_right hqorder.le]
    · have ho : q.1 ∈ outside p := mem_outside.mpr ⟨by
        intro he
        exact hqp (Prod.ext he h₂₂.symm), by omega⟩
      apply Finset.mem_union_right
      apply Finset.mem_image.mpr
      refine ⟨q.1, ho, ?_⟩
      simp [f₂, h₂₂, min_eq_right hqorder.le, max_eq_left hqorder.le]
  calc
    (adjacent p).card ≤ ((outside p).image f₁ ∪ (outside p).image f₂).card :=
      Finset.card_le_card hsubset
    _ ≤ ((outside p).image f₁).card + ((outside p).image f₂).card :=
      Finset.card_union_le _ _
    _ ≤ (outside p).card + (outside p).card :=
      add_le_add Finset.card_image_le Finset.card_image_le
    _ = 2 * (k - 2) := by rw [outside_card hp]; omega

theorem disjointPairs_eq {k : ℕ} (p : Fin k × Fin k) :
    disjointPairs p = ((outside p) ×ˢ (outside p)).filter (fun q => q.1 < q.2) := by
  ext q
  simp only [mem_disjointPairs, mem_pairs, Finset.mem_filter, Finset.mem_product, mem_outside]
  constructor
  · rintro ⟨horder, h₁₁, h₁₂, h₂₁, h₂₂⟩
    exact ⟨⟨⟨h₁₁, h₁₂⟩, ⟨h₂₁, h₂₂⟩⟩, horder⟩
  · rintro ⟨⟨⟨h₁₁, h₁₂⟩, ⟨h₂₁, h₂₂⟩⟩, horder⟩
    exact ⟨horder, h₁₁, h₁₂, h₂₁, h₂₂⟩

theorem disjointPairs_card {k : ℕ} {p : Fin k × Fin k} (hp : p ∈ pairs k) :
    (disjointPairs p).card = (k - 2).choose 2 := by
  rw [disjointPairs_eq, Finset.card_product_filter_lt, outside_card hp]

theorem choose_two_mul_pred (k : ℕ) : k.choose 2 * (k - 2) = 3 * k.choose 3 := by
  have h : k.choose 3 * 3 = k.choose 2 * (k - 2) := by
    simpa only [show (3 : ℕ).choose 2 = 3 by decide, show (3 : ℕ) - 2 = 1 by decide,
      Nat.choose_one_right] using Nat.choose_mul (n := k) (k := 3) (s := 2) (by decide)
  calc
    k.choose 2 * (k - 2) = k.choose 3 * 3 := h.symm
    _ = 3 * k.choose 3 := Nat.mul_comm _ _

theorem choose_two_mul_choose_pred_two (k : ℕ) :
    k.choose 2 * (k - 2).choose 2 = 6 * k.choose 4 := by
  have h : k.choose 4 * 6 = k.choose 2 * (k - 2).choose 2 := by
    simpa only [show (4 : ℕ).choose 2 = 6 by decide, show (4 : ℕ) - 2 = 2 by decide]
      using Nat.choose_mul (n := k) (k := 4) (s := 2) (by decide)
  calc
    k.choose 2 * (k - 2).choose 2 = k.choose 4 * 6 := h.symm
    _ = 6 * k.choose 4 := Nat.mul_comm _ _

end SingletonTransfer.CollisionPairs
