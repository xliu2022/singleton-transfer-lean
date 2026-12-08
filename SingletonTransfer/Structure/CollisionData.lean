module

public import SingletonTransfer.Constructions.RootPalette
public import Mathlib.Algebra.BigOperators.Fin

/-!
# A disjoint family of actual data collisions

Choose the unique root position, its root label, a repeated data vertex,
and the remaining data coordinates.  This parametrizes a set of forbidden
tuples injectively, so its full weight can be subtracted from the ordinary
root extension.  No collision deficit is assumed.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Palette

open scoped BigOperators

variable {n q : ℕ} {V : Type*}

/-- The two first data positions collide; there is exactly one root. -/
def oneRootCollisionTuple (a : Fin (n + 3) × Fin q × V × (Fin n → V)) :
    Fin (n + 3) → V ⊕ Fin q :=
  Fin.insertNth a.1 (Sum.inr a.2.1)
    (Sum.inl ∘ Fin.cons a.2.2.1 (Fin.cons a.2.2.1 a.2.2.2))

theorem oneRootCollisionTuple_eq_root_iff
    (a : Fin (n + 3) × Fin q × V × (Fin n → V)) (i : Fin (n + 3)) (r : Fin q) :
    oneRootCollisionTuple a i = Sum.inr r ↔ i = a.1 ∧ a.2.1 = r := by
  rcases Fin.eq_self_or_eq_succAbove a.1 i with rfl | ⟨j, rfl⟩
  · simp [oneRootCollisionTuple]
  · simp [oneRootCollisionTuple, Fin.succAbove_ne]

theorem oneRootCollisionTuple_injective :
    Function.Injective (oneRootCollisionTuple (n := n) (q := q) (V := V)) := by
  rintro ⟨i, r, v, t⟩ ⟨j, r', v', t'⟩ h
  have hi : i = j := ((oneRootCollisionTuple_eq_root_iff (j, r', v', t') i r).mp (by
    rw [← h]
    simp [oneRootCollisionTuple])).1
  subst j
  have he := Fin.insertNth_inj.mp h
  have hr : r = r' := Sum.inr.inj he.1
  subst r'
  have hv : v = v' := by
    have hh := congrFun he.2 0
    simpa only [Function.comp_apply, Fin.cons_zero, Sum.inl.injEq] using hh
  subst v'
  have ht : t = t' := by
    funext j
    have hh := congrFun he.2 j.succ.succ
    simpa only [Function.comp_apply, Fin.cons_succ, Sum.inl.injEq] using hh
  subst t'
  rfl

theorem oneRootCollisionTuple_mem_rootExtension [Fintype V]
    (P : Palette (n + 3) V) (a : Fin (n + 3) × Fin q × V × (Fin n → V)) :
    oneRootCollisionTuple a ∈ (P.rootExtension q).tuples := by
  apply mem_rootExtension.mpr
  right
  refine ⟨⟨a.1, a.2.1, by simp [oneRootCollisionTuple]⟩, ?_⟩
  intro i j r hi hj
  exact ((oneRootCollisionTuple_eq_root_iff a i r).mp hi).1.trans
    ((oneRootCollisionTuple_eq_root_iff a j r).mp hj).1.symm

theorem oneRootCollisionTuple_not_injective
    (a : Fin (n + 3) × Fin q × V × (Fin n → V)) :
    ¬ Function.Injective (oneRootCollisionTuple a) := by
  intro hi
  have he : oneRootCollisionTuple a (a.1.succAbove 0) =
      oneRootCollisionTuple a (a.1.succAbove 1) := by
    simp [oneRootCollisionTuple]
  have h01 : (0 : Fin (n + 2)) = 1 := Fin.succAbove_right_injective (hi he)
  have := congrArg Fin.val h01
  norm_num at this

theorem prod_oneRootCollisionTuple (w : V ⊕ Fin q → ℝ)
    (a : Fin (n + 3) × Fin q × V × (Fin n → V)) :
    (∏ i, w (oneRootCollisionTuple a i)) =
      w (Sum.inr a.2.1) * w (Sum.inl a.2.2.1)^2 *
        ∏ j, w (Sum.inl (a.2.2.2 j)) := by
  rw [Fin.prod_univ_succAbove _ a.1]
  simp only [oneRootCollisionTuple, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove,
    Function.comp_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  ring

/-- Exact mass of the explicitly parametrized collision family. -/
theorem sum_oneRootCollisionTuple [Fintype V] (w : V ⊕ Fin q → ℝ) :
    (∑ a : Fin (n + 3) × Fin q × V × (Fin n → V), ∏ i, w (oneRootCollisionTuple a i)) =
      ((n + 3 : ℕ) : ℝ) * (∑ r, w (Sum.inr r)) *
        (∑ v, w (Sum.inl v))^n * ∑ v, w (Sum.inl v)^2 := by
  simp_rw [prod_oneRootCollisionTuple]
  simp only [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum]
  rw [sum_tuple_weight (k := n) (fun v : V => w (Sum.inl v))]
  simp only [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- The ordinary extension loses the entire displayed data collision term. -/
theorem weightedValue_simpleRootExtension_add_dataCollision_le
    [Fintype V] (P : Palette (n + 3) V) (q : ℕ)
    {w : V ⊕ Fin q → ℝ} (hw : ∀ x, 0 ≤ w x) :
    weightedValue (P.simpleRootExtension q) w +
      ((n + 3 : ℕ) : ℝ) * (∑ r, w (Sum.inr r)) *
        (∑ v, w (Sum.inl v))^n * ∑ v, w (Sum.inl v)^2 ≤
      weightedValue (P.rootExtension q) w := by
  classical
  let B := Finset.univ.image (oneRootCollisionTuple (n := n) (q := q) (V := V))
  have hB : B ⊆ (P.rootExtension q).tuples := by
    intro t ht
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp ht
    exact oneRootCollisionTuple_mem_rootExtension P a
  have hdisj : Disjoint (P.simpleRootExtension q).tuples B := by
    apply Finset.disjoint_left.mpr
    intro t ht htb
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp htb
    exact oneRootCollisionTuple_not_injective a (mem_simpleRootExtension.mp ht).2
  have hmass : (∑ t ∈ B, ∏ i, w (t i)) =
      ((n + 3 : ℕ) : ℝ) * (∑ r, w (Sum.inr r)) *
        (∑ v, w (Sum.inl v))^n * ∑ v, w (Sum.inl v)^2 := by
    rw [Finset.sum_image]
    · exact sum_oneRootCollisionTuple w
    · exact fun _ _ _ _ h => oneRootCollisionTuple_injective h
  rw [← hmass, weightedValue, ← Finset.sum_union hdisj]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.union_subset (fun _ h => (mem_simpleRootExtension.mp h).1) hB
  · intro t _ _
    exact Finset.prod_nonneg fun i _ => hw (t i)

end SingletonTransfer.Palette
