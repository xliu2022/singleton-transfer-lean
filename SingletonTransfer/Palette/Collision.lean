module

public import SingletonTransfer.Palette.Lagrangian
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Logic.Equiv.Prod

/-!
# Weighted collision bounds

Only collisions in a specified set of colors are charged. This permits root
colors to retain their weights while data colors are split into many copies.
-/

@[expose] public section

namespace SingletonTransfer.Palette

open scoped BigOperators

universe u
variable {k : ℕ} {V : Type u} [Fintype V]

/-- Probability that two specified positions use the same color in `A`. -/
noncomputable def pairCollisionMass (A : Set V) (w : V → ℝ) (i j : Fin k) : ℝ := by
  classical
  exact ∑ t : Fin k → V, if t i = t j ∧ t i ∈ A then ∏ a, w (t a) else 0

/-- Splitting off one coordinate computes the pair-collision mass exactly. -/
theorem pairCollisionMass_eq (A : Set V) [DecidablePred (· ∈ A)] (w : V → ℝ) (i j : Fin k) (hji : j ≠ i) :
    pairCollisionMass A w i j =
      ∑ r : {a : Fin k // a ≠ i} → V,
        if r ⟨j, hji⟩ ∈ A then w (r ⟨j, hji⟩) * ∏ a, w (r a) else 0 := by
  classical
  let E := Equiv.funSplitAt i V
  have heq : pairCollisionMass A w i j =
      ∑ p : V × ({a : Fin k // a ≠ i} → V),
        if p.1 = p.2 ⟨j, hji⟩ ∧ p.1 ∈ A then w p.1 * ∏ a, w (p.2 a) else 0 := by
    apply Fintype.sum_equiv E
    intro t
    dsimp [E, Equiv.funSplitAt, Equiv.piSplitAt]
    by_cases ht : t i = t j ∧ t i ∈ A
    · simpa only [ite_eq_left ht] using
        (Fintype.prod_eq_mul_prod_subtype_ne (fun a => w (t a)) i)
    · simp only [ite_eq_right ht]
  rw [heq, Fintype.sum_prod_type_right]
  apply Finset.sum_congr rfl
  intro r _
  by_cases hA : r ⟨j, hji⟩ ∈ A
  · have hcond : ∀ v : V, (v = r ⟨j, hji⟩ ∧ v ∈ A) ↔ v = r ⟨j, hji⟩ := by
      intro v
      exact ⟨And.left, fun h => ⟨h, h ▸ hA⟩⟩
    simp [hcond, hA]
  · have hcond : ∀ v : V, ¬(v = r ⟨j, hji⟩ ∧ v ∈ A) := by
      rintro v ⟨rfl, hv⟩
      exact hA hv
    simp [hcond, hA]

/-- One pair contributes at most the largest mass of a color in `A`. -/
theorem pairCollisionMass_le (A : Set V) {w : V → ℝ} (hw : IsProbabilityWeight w)
    {B : ℝ} (hB : 0 ≤ B) (hmax : ∀ v ∈ A, w v ≤ B)
    (i j : Fin k) (hij : i ≠ j) : pairCollisionMass A w i j ≤ B := by
  classical
  rw [pairCollisionMass_eq A w i j (Ne.symm hij)]
  calc
    (∑ r : {a : Fin k // a ≠ i} → V,
        if r ⟨j, Ne.symm hij⟩ ∈ A then
          w (r ⟨j, Ne.symm hij⟩) * ∏ a, w (r a) else 0) ≤
        ∑ r : {a : Fin k // a ≠ i} → V, B * ∏ a, w (r a) := by
      apply Finset.sum_le_sum
      intro r _
      have hp : 0 ≤ ∏ a, w (r a) := Finset.prod_nonneg fun a _ => hw.1 (r a)
      split
      · exact mul_le_mul_of_nonneg_right (hmax _ ‹_›) hp
      · exact mul_nonneg hB hp
    _ = B := by
      rw [← Finset.mul_sum, ← Fintype.prod_sum]
      simp [hw.2]

/-- Probability of at least one collision using a color in `A`. -/
noncomputable def collisionMass (A : Set V) (w : V → ℝ) : ℝ := by
  classical
  exact ∑ t : Fin k → V,
    if ∃ i j : Fin k, i ≠ j ∧ t i = t j ∧ t i ∈ A then ∏ a, w (t a) else 0

theorem collisionMass_nonneg (A : Set V) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) :
    0 ≤ collisionMass (k := k) A w := by
  classical
  apply Finset.sum_nonneg
  intro t _
  split
  · exact Finset.prod_nonneg fun a _ => hw (t a)
  · exact le_rfl

/-- A finite union bound over ordered pairs of positions. The coefficient `k²`
is deliberately coarse; it is sufficient for the cloning limit. -/
theorem collisionMass_le (A : Set V) {w : V → ℝ} (hw : IsProbabilityWeight w)
    {B : ℝ} (hB : 0 ≤ B) (hmax : ∀ v ∈ A, w v ≤ B) :
    collisionMass (k := k) A w ≤ (k : ℝ) ^ 2 * B := by
  classical
  let b (t : Fin k → V) (i j : Fin k) : ℝ :=
    if i ≠ j ∧ t i = t j ∧ t i ∈ A then ∏ a, w (t a) else 0
  have hb : ∀ t i j, 0 ≤ b t i j := by
    intro t i j
    dsimp [b]
    split
    · exact Finset.prod_nonneg fun a _ => hw.1 (t a)
    · exact le_rfl
  have hunion : collisionMass (k := k) A w ≤ ∑ t : Fin k → V, ∑ i : Fin k, ∑ j : Fin k, b t i j := by
    apply Finset.sum_le_sum
    intro t _
    change (if ∃ i j : Fin k, i ≠ j ∧ t i = t j ∧ t i ∈ A then ∏ a, w (t a) else 0) ≤ _
    split
    · rename_i h
      obtain ⟨i, j, hij, ht, hA⟩ := h
      have hsingle : b t i j ≤ ∑ i : Fin k, ∑ j : Fin k, b t i j :=
        (Finset.single_le_sum (fun a _ => hb t i a) (Finset.mem_univ j)).trans
          (Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun b _ => hb t a b)
            (Finset.mem_univ i))
      have hentry : b t i j = ∏ a, w (t a) := by
        exact ite_eq_left ⟨hij, ht, hA⟩
      rw [hentry] at hsingle
      exact hsingle
    · exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hb t i j
  have hpair : ∀ i j : Fin k, (∑ t : Fin k → V, b t i j) ≤ B := by
    intro i j
    by_cases hij : i = j
    · subst j
      simpa [b] using hB
    · simpa [b, pairCollisionMass, hij] using pairCollisionMass_le A hw hB hmax i j hij
  calc
    collisionMass (k := k) A w ≤ ∑ t : Fin k → V, ∑ i : Fin k, ∑ j : Fin k, b t i j := hunion
    _ = ∑ i : Fin k, ∑ j : Fin k, ∑ t : Fin k → V, b t i j := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ ≤ ∑ _i : Fin k, ∑ _j : Fin k, B :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpair i j
    _ = (k : ℝ) ^ 2 * B := by simp [pow_two, mul_assoc]

/-- Delete precisely the tuples that repeat a color. -/
noncomputable def rainbowPart (P : Palette k V) : Palette k V := by
  classical
  exact ⟨P.tuples.filter Function.Injective⟩

omit [Fintype V] in
@[simp] theorem mem_rainbowPart {P : Palette k V} {t : Fin k → V} :
    t ∈ P.rainbowPart.tuples ↔ t ∈ P.tuples ∧ Function.Injective t := by
  classical
  simp [rainbowPart]

omit [Fintype V] in
theorem rainbowPart_rainbow (P : Palette k V) : P.rainbowPart.Rainbow :=
  fun _ ht => (mem_rainbowPart.mp ht).2

omit [Fintype V] in
theorem Symmetric.rainbowPart {P : Palette k V} (hP : P.Symmetric) :
    P.rainbowPart.Symmetric := by
  intro σ t ht
  exact mem_rainbowPart.mpr ⟨hP σ t (mem_rainbowPart.mp ht).1,
    (mem_rainbowPart.mp ht).2.comp σ.injective⟩

/-- Deleting repeated-color tuples loses no more than the total collision mass.
The hypothesis only identifies which colors can repeat in an allowed tuple. -/
theorem weightedValue_rainbowPart_ge_sub_collisionMass (P : Palette k V)
    (A : Set V) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v)
    (hA : ∀ t ∈ P.tuples, ∀ i j, i ≠ j → t i = t j → t i ∈ A) :
    weightedValue P w - collisionMass (k := k) A w ≤ weightedValue P.rainbowPart w := by
  classical
  have hsplit : weightedValue P w = weightedValue P.rainbowPart w +
      ∑ t ∈ P.tuples, if ¬Function.Injective t then ∏ a, w (t a) else 0 := by
    simp only [weightedValue, rainbowPart, Finset.sum_filter]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t _
    by_cases ht : Function.Injective t <;> simp [ht]
  have hremoved : (∑ t ∈ P.tuples, if ¬Function.Injective t then ∏ a, w (t a) else 0) ≤
      collisionMass (k := k) A w := by
    calc
      (∑ t ∈ P.tuples, if ¬Function.Injective t then ∏ a, w (t a) else 0) ≤
          ∑ t ∈ P.tuples,
            if ∃ i j : Fin k, i ≠ j ∧ t i = t j ∧ t i ∈ A then ∏ a, w (t a) else 0 := by
        apply Finset.sum_le_sum
        intro t ht
        by_cases hinj : Function.Injective t
        · simp only [hinj, not_true_eq_false, ite_false]
          split
          · exact Finset.prod_nonneg fun a _ => hw (t a)
          · exact le_rfl
        · obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp hinj
          have hevent : ∃ i j : Fin k, i ≠ j ∧ t i = t j ∧ t i ∈ A :=
            ⟨i, j, hne, hij, hA t ht i j hne hij⟩
          simp [hinj, hevent]
      _ ≤ collisionMass (k := k) A w := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        intro t _ _
        split
        · exact Finset.prod_nonneg fun a _ => hw (t a)
        · exact le_rfl
  rw [sub_le_iff_le_add]
  rw [hsplit]
  exact add_le_add_right hremoved _

/-- A uniform upper bound on the masses of repeatable colors gives a quantitative
rainbow approximation. -/
theorem weightedValue_rainbowPart_ge (P : Palette k V) (A : Set V)
    {w : V → ℝ} (hw : IsProbabilityWeight w) {B : ℝ} (hB : 0 ≤ B)
    (hmax : ∀ v ∈ A, w v ≤ B)
    (hA : ∀ t ∈ P.tuples, ∀ i j, i ≠ j → t i = t j → t i ∈ A) :
    weightedValue P w - (k : ℝ) ^ 2 * B ≤ weightedValue P.rainbowPart w := by
  exact (sub_le_sub_left (collisionMass_le A hw hB hmax) _).trans
    (weightedValue_rainbowPart_ge_sub_collisionMass P A hw.1 hA)

end SingletonTransfer.Palette
