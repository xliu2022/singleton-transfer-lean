module

public import SingletonTransfer.Palette.Stationarity
public import Mathlib.Data.Fintype.BigOperators

/-!
# Conditional-degree bounds for rainbow palettes

After fixing one color in one position, every remaining position avoids that
color. Restricting a tuple to those positions is injective, so its total weight
is bounded by the product of the remaining color mass. This gives the bound
used in the moment estimates of the product argument.
-/

@[expose] public section

namespace SingletonTransfer.Palette

open scoped BigOperators

universe u
variable {k : ℕ} {V : Type u} [Fintype V]

/-- In a rainbow relation, fixing color `x` at one position leaves at most
`(1 - w x)^(k-1)` weight in the other positions. -/
theorem conditionalDegree_le_one_sub_weight_pow (P : Palette k V) (hP : P.Rainbow)
    {w : V → ℝ} (hw : IsProbabilityWeight w) (s : Fin k) (x : V) :
    conditionalDegree P w s x ≤ (1 - w x) ^ (k - 1) := by
  classical
  let S := P.tuples.filter (fun t => t s = x)
  let I := {i : Fin k // i ≠ s}
  let U := {v : V // v ≠ x}
  let f : S → (I → U) := fun t i => ⟨t.val i.val, by
    have ht := Finset.mem_filter.mp t.property
    intro hi
    exact i.property (hP t.val ht.1 (hi.trans ht.2.symm))⟩
  have hf : Function.Injective f := by
    intro t u h
    apply Subtype.ext
    funext i
    by_cases hi : i = s
    · subst i
      exact (Finset.mem_filter.mp t.property).2.trans
        (Finset.mem_filter.mp u.property).2.symm
    · exact congrArg Subtype.val (congrFun h (⟨i, hi⟩ : I))
  have heq : conditionalDegree P w s x = ∑ t : S, ∏ i : I, w (f t i).val := by
    calc
      conditionalDegree P w s x =
          ∑ t ∈ S, ∏ i ∈ Finset.univ.erase s, w (t i) := by
        simp [S, conditionalDegree, Finset.sum_filter]
      _ = ∑ t : S, ∏ i ∈ Finset.univ.erase s, w (t.val i) :=
        (Finset.sum_coe_sort S (fun t => ∏ i ∈ Finset.univ.erase s, w (t i))).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro t _
        change (∏ i ∈ Finset.univ.erase s, w (t.val i)) = ∏ i : I, w (t.val i.val)
        exact Finset.prod_subtype _ (by intro i; simp) _
  have hsum : (∑ t : S, ∏ i : I, w (f t i).val) ≤
      ∑ r : I → U, ∏ i : I, w (r i).val := by
    apply Finset.sum_le_sum_of_injOn f hf.injOn (Finset.subset_univ _)
    · intro t _
      exact le_rfl
    · intro r _ _
      exact Finset.prod_nonneg fun i _ => hw.1 (r i).val
  have hm : (∑ v : U, w v.val) = 1 - w x := by
    have h := Fintype.sum_eq_add_sum_subtype_ne w x
    rw [hw.2] at h
    linarith
  have hI : Fintype.card I = k - 1 := by
    simp [I, Fintype.card_subtype_compl]
  calc
    conditionalDegree P w s x = ∑ t : S, ∏ i : I, w (f t i).val := heq
    _ ≤ ∑ r : I → U, ∏ i : I, w (r i).val := hsum
    _ = ∏ _i : I, ∑ v : U, w v.val :=
      (Fintype.prod_sum (fun (_ : I) (v : U) => w v.val)).symm
    _ = (1 - w x) ^ (k - 1) := by
      simp only [hm, Finset.prod_const, Finset.card_univ, hI]

/-- Every conditional degree of a rainbow palette is at most one. -/
theorem conditionalDegree_le_one (P : Palette k V) (hP : P.Rainbow)
    {w : V → ℝ} (hw : IsProbabilityWeight w) (s : Fin k) (x : V) :
    conditionalDegree P w s x ≤ 1 := by
  apply (conditionalDegree_le_one_sub_weight_pow P hP hw s x).trans
  exact pow_le_one₀ (sub_nonneg.mpr (hw.le_one x)) (by linarith [hw.1 x])

/-- Stationarity turns the conditional-degree bound into a bound on every
positive weight of a rainbow optimum. -/
theorem lagrangian_le_one_sub_weight_pow (P : Palette k V) (hP : P.Rainbow)
    (hk : 0 < k) {w : V → ℝ} (hw : IsProbabilityWeight w)
    (hopt : weightedValue P w = lagrangian P) {x : V} (hx : 0 < w x) :
    lagrangian P ≤ (1 - w x) ^ (k - 1) := by
  have h : (k : ℝ) * lagrangian P ≤ (k : ℝ) * (1 - w x) ^ (k - 1) := by
    calc
      (k : ℝ) * lagrangian P = totalDegree P w x :=
        (totalDegree_eq_mul_lagrangian P hw hopt hx).symm
      _ ≤ ∑ _s : Fin k, (1 - w x) ^ (k - 1) :=
        Finset.sum_le_sum fun s _ => conditionalDegree_le_one_sub_weight_pow P hP hw s x
      _ = _ := by simp
  have hkp : (0 : ℝ) < k := by exact_mod_cast hk
  nlinarith

end SingletonTransfer.Palette
