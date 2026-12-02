module

public import SingletonTransfer.Palette.SharpCollision
public import SingletonTransfer.Constructions.OrdinaryRoot

/-!
# The binomial error for simple root extensions

The sharp collision bound also applies when only data colors are copied and
the q root colors remain fixed. This strengthens the earlier coarse estimate.
-/

@[expose] public section

namespace SingletonTransfer.Palette

universe u
variable {k q L : ℕ} {V : Type u} [Fintype V]

/-- Simple root extensions lose at most `choose k 2 / L` after data cloning. -/
theorem weightedValue_simpleRootExtension_blowup_ge_choose (P : Palette k V)
    {w : V ⊕ Fin q → ℝ} (hw : IsProbabilityWeight w) (hL : 0 < L) :
    weightedValue (P.rootExtension q) w - (k.choose 2 : ℝ) / L ≤
      weightedValue ((P.blowup L).simpleRootExtension q) (rootLiftWeight L w) := by
  let A : Set ((V × Fin L) ⊕ Fin q) := Set.range Sum.inl
  have hmax : ∀ x ∈ A, rootLiftWeight L w x ≤ 1 / (L : ℝ) := by
    rintro x ⟨v, rfl⟩
    exact div_le_div_of_nonneg_right (hw.le_one (Sum.inl v.1)) (Nat.cast_nonneg _)
  have hA : ∀ t ∈ ((P.blowup L).rootExtension q).tuples,
      ∀ i j, i ≠ j → t i = t j → t i ∈ A := by
    intro t ht i j hij he
    cases hti : t i with
    | inl x => exact ⟨x, rfl⟩
    | inr r =>
      exact (hij (rootExtension_distinctRoots (P.blowup L) ht i j r hti
        (he.symm.trans hti))).elim
  have h := weightedValue_rainbowPart_ge_choose ((P.blowup L).rootExtension q) A
    (hw.rootLiftWeight hL) (by positivity : 0 ≤ 1 / (L : ℝ)) hmax hA
  rw [weightedValue_rootExtension_blowup P w hL, rainbowPart_rootExtension] at h
  simpa only [mul_one_div] using h

/-- The same binomial error controls the Lagrangian, with the q roots fixed. -/
theorem lagrangian_simpleRootExtension_blowup_ge_choose [Nonempty V]
    (P : Palette k V) (hL : 0 < L) :
    lagrangian (P.rootExtension q) - (k.choose 2 : ℝ) / L ≤
      lagrangian ((P.blowup L).simpleRootExtension q) := by
  obtain ⟨w, hw, he⟩ := exists_weightedValue_eq_lagrangian (P.rootExtension q)
  have h := weightedValue_simpleRootExtension_blowup_ge_choose P hw hL
  rw [he] at h
  exact h.trans (weightedValue_le_lagrangian _ (hw.rootLiftWeight hL))

end SingletonTransfer.Palette
