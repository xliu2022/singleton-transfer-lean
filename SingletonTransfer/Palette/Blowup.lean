module

public import SingletonTransfer.Palette.Clone
public import SingletonTransfer.Constructions.RootPalette

/-!
# Equal-weight data blowups

All old data colors have `L` copies. In a rooted construction the roots are kept
fixed; they are not copied. These exact identities precede the collision estimate
needed when mixed tuples are required to be injective.
-/

@[expose] public section

namespace SingletonTransfer.Palette

noncomputable section

open scoped BigOperators

universe u v
variable {k q L : ℕ} {V : Type u} {W : Type v} [Fintype V]

/-- The full `L`-fold blowup of the data palette. -/
noncomputable def blowup (P : Palette k V) (L : ℕ) : Palette k (V × Fin L) :=
  P.clone Prod.fst

@[simp] theorem mem_blowup {P : Palette k V} {t : Fin k → V × Fin L} :
    t ∈ (P.blowup L).tuples ↔ Prod.fst ∘ t ∈ P.tuples := mem_clone

theorem Rainbow.blowup {P : Palette k V} (hP : P.Rainbow) : (P.blowup L).Rainbow :=
  hP.clone Prod.fst

theorem Symmetric.blowup {P : Palette k V} (hP : P.Symmetric) :
    (P.blowup L).Symmetric := hP.clone Prod.fst

theorem lagrangian_blowup (P : Palette k V) (hL : 0 < L) :
    lagrangian (P.blowup L) = lagrangian P := by
  apply lagrangian_clone
  intro v
  exact ⟨(v, ⟨0, hL⟩), rfl⟩

/-- Copying data colors preserves homomorphism-freeness for every forbidden
palette, so it also preserves avoidance of an arbitrary forbidden family. -/
theorem HomFree.blowup {P : Palette k V} {A : Palette k W} (hP : P.HomFree A) :
    (P.blowup L).HomFree A := hP.precomp (cloneProjection P Prod.fst)

theorem homFree_blowup_iff (P : Palette k V) (A : Palette k W) (hL : 0 < L) :
    (P.blowup L).HomFree A ↔ P.HomFree A := by
  constructor
  · intro h
    exact h.precomp (cloneSection P (fun v => ⟨(v, (⟨0, hL⟩ : Fin L)), rfl⟩))
  · exact HomFree.blowup

/-- Split each data weight equally between its `L` copies. -/
def splitWeight (L : ℕ) (w : V → ℝ) (x : V × Fin L) : ℝ := w x.1 / L

omit [Fintype V] in
theorem splitWeight_nonneg {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) :
    ∀ x, 0 ≤ splitWeight L w x := fun x => div_nonneg (hw x.1) (Nat.cast_nonneg _)

theorem pushWeight_splitWeight (w : V → ℝ) (hL : 0 < L) :
    pushWeight Prod.fst (splitWeight L w) = w := by
  classical
  funext v
  simp only [pushWeight, Finset.sum_filter]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  simp [splitWeight]
  exact mul_div_cancel₀ (w v) (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hL))

theorem sum_splitWeight (w : V → ℝ) (hL : 0 < L) :
    ∑ x, splitWeight L w x = ∑ v, w v := by
  rw [← sum_pushWeight Prod.fst (splitWeight L w), pushWeight_splitWeight w hL]

theorem IsProbabilityWeight.splitWeight {w : V → ℝ} (hw : IsProbabilityWeight w)
    (hL : 0 < L) : IsProbabilityWeight (splitWeight L w) :=
  ⟨splitWeight_nonneg hw.1, (sum_splitWeight w hL).trans hw.2⟩

theorem weightedValue_blowup (P : Palette k V) (w : V → ℝ) (hL : 0 < L) :
    weightedValue (P.blowup L) (splitWeight L w) = weightedValue P w := by
  rw [blowup, weightedValue_clone, pushWeight_splitWeight w hL]

/-- Lift a rooted weight by copying only the data colors. -/
def rootLiftWeight (L : ℕ) (w : V ⊕ Fin q → ℝ) : (V × Fin L) ⊕ Fin q → ℝ :=
  Sum.elim (splitWeight L (w ∘ Sum.inl)) (w ∘ Sum.inr)

omit [Fintype V] in
theorem rootLiftWeight_nonneg {w : V ⊕ Fin q → ℝ} (hw : ∀ x, 0 ≤ w x) :
    ∀ x, 0 ≤ rootLiftWeight L w x := by
  intro x
  cases x with
  | inl x => exact div_nonneg (hw (Sum.inl x.1)) (Nat.cast_nonneg _)
  | inr r => exact hw (Sum.inr r)

theorem sum_rootLiftWeight (w : V ⊕ Fin q → ℝ) (hL : 0 < L) :
    ∑ x, rootLiftWeight L w x = ∑ x, w x := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  change (∑ x, splitWeight L (w ∘ Sum.inl) x) + _ = _
  rw [sum_splitWeight (w ∘ Sum.inl) hL]
  rfl

theorem IsProbabilityWeight.rootLiftWeight {w : V ⊕ Fin q → ℝ}
    (hw : IsProbabilityWeight w) (hL : 0 < L) : IsProbabilityWeight (rootLiftWeight L w) :=
  ⟨rootLiftWeight_nonneg hw.1, (sum_rootLiftWeight w hL).trans hw.2⟩

/-- Adding roots commutes with this exact weighted data blowup. In particular,
the number and weights of the roots have not changed. -/
theorem weightedValue_rootExtension_blowup (P : Palette k V)
    (w : V ⊕ Fin q → ℝ) (hL : 0 < L) :
    weightedValue ((P.blowup L).rootExtension q) (rootLiftWeight L w) =
      weightedValue (P.rootExtension q) w := by
  rw [weightedValue_rootExtension_eq, weightedValue_rootExtension_eq]
  change rootPolynomial q k (∑ x, splitWeight L (w ∘ Sum.inl) x) (w ∘ Sum.inr) -
      (∑ x, splitWeight L (w ∘ Sum.inl) x) ^ k +
        weightedValue (P.blowup L) (splitWeight L (w ∘ Sum.inl)) = _
  rw [sum_splitWeight (w ∘ Sum.inl) hL, weightedValue_blowup P (w ∘ Sum.inl) hL]
  rfl

end
end SingletonTransfer.Palette
