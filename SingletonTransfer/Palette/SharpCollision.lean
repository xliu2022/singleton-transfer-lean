module

public import SingletonTransfer.Palette.Collision
public import Mathlib.Data.Finset.Prod

/-!
# The binomial collision bound

Each collision is charged to a strictly ordered pair of positions. There are
exactly `k.choose 2` such pairs, giving the manuscript's coefficient.
-/

@[expose] public section

namespace SingletonTransfer.Palette

open scoped BigOperators

universe u
variable {k : ℕ} {V : Type u} [Fintype V]

/-- The union bound over unordered pairs of positions, with its exact count. -/
theorem collisionMass_le_choose (A : Set V) {w : V → ℝ}
    (hw : IsProbabilityWeight w) {B : ℝ} (hB : 0 ≤ B)
    (hmax : ∀ v ∈ A, w v ≤ B) :
    collisionMass (k := k) A w ≤ (k.choose 2 : ℝ) * B := by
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
    · rename_i h
      obtain ⟨i, j, hij, he, hA⟩ := h
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hp : (i, j) ∈ pairs := by simp [pairs, hlt]
        have hs := Finset.single_le_sum (fun p _ => hb t p) hp
        have hentry : b t (i, j) = ∏ a, w (t a) := ite_eq_left ⟨he, hA⟩
        rw [hentry] at hs
        exact hs
      · have hp : (j, i) ∈ pairs := by simp [pairs, hgt]
        have hs := Finset.single_le_sum (fun p _ => hb t p) hp
        have hA' : t j ∈ A := he ▸ hA
        have hentry : b t (j, i) = ∏ a, w (t a) := ite_eq_left ⟨he.symm, hA'⟩
        rw [hentry] at hs
        exact hs
    · exact Finset.sum_nonneg fun p _ => hb t p
  calc
    collisionMass (k := k) A w ≤ ∑ t : Fin k → V, ∑ p ∈ pairs, b t p := hunion
    _ = ∑ p ∈ pairs, ∑ t : Fin k → V, b t p := Finset.sum_comm
    _ ≤ ∑ _p ∈ pairs, B := by
      apply Finset.sum_le_sum
      intro p hp
      have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      exact pairCollisionMass_le A hw hB hmax p.1 p.2 (ne_of_lt hlt)
    _ = (k.choose 2 : ℝ) * B := by simp [hcard]

/-- Removing repeated-color tuples loses at most the binomial collision bound. -/
theorem weightedValue_rainbowPart_ge_choose (P : Palette k V) (A : Set V)
    {w : V → ℝ} (hw : IsProbabilityWeight w) {B : ℝ} (hB : 0 ≤ B)
    (hmax : ∀ v ∈ A, w v ≤ B)
    (hA : ∀ t ∈ P.tuples, ∀ i j, i ≠ j → t i = t j → t i ∈ A) :
    weightedValue P w - (k.choose 2 : ℝ) * B ≤ weightedValue P.rainbowPart w :=
  (sub_le_sub_left (collisionMass_le_choose A hw hB hmax) _).trans
    (weightedValue_rainbowPart_ge_sub_collisionMass P A hw.1 hA)

end SingletonTransfer.Palette
