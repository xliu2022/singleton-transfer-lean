module

public import SingletonTransfer.Weighted.DenseRelation
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Set.Finite.Lattice

/-!
# The dual inequality for finite weighted Hall conditions

The nonnegative potential inequality is proved by removing the smallest positive
level of the row potential. Its row support and column neighborhood satisfy the
weighted Hall inequality, and the remaining positive support is strictly smaller.
Shifting arbitrary potentials then yields the dual inequality for transport.
-/

@[expose] public section

namespace SingletonTransfer.WeightedKernel

open scoped BigOperators

universe u
variable {X : Type u} [Fintype X]

private theorem sum_weight_sub_indicator [DecidableEq X] (r f : X → ℝ)
    (S : Finset X) (δ : ℝ) :
    (∑ x, r x * (f x - if x ∈ S then δ else 0)) =
      (∑ x, r x * f x) - δ * ∑ x ∈ S, r x := by
  classical
  simp only [mul_sub, mul_ite, mul_zero, Finset.sum_sub_distrib]
  congr 1
  rw [← Finset.sum_filter]
  have hfilter : Finset.univ.filter (fun x => x ∈ S) = S := by ext x; simp
  rw [hfilter, ← Finset.sum_mul, mul_comm]

/-- Weighted Hall inequalities imply comparison of nonnegative potentials
which are ordered across every allowed edge. -/
theorem hall_weighted_sum_le (G : X → X → Prop) {r c : X → ℝ}
    (hr : ∀ x, 0 ≤ r x) (hc : ∀ y, 0 ≤ c y)
    (hHall : ∀ S : Finset X, (∑ x ∈ S, r x) ≤ ∑ y ∈ neighbors G S, c y)
    {f g : X → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ y, 0 ≤ g y)
    (hfg : ∀ x y, G x y → f x ≤ g y) :
    (∑ x, r x * f x) ≤ ∑ y, c y * g y := by
  classical
  have aux : ∀ n : ℕ, ∀ f g : X → ℝ,
      (Finset.univ.filter (fun x => 0 < f x)).card = n →
      (∀ x, 0 ≤ f x) → (∀ y, 0 ≤ g y) →
      (∀ x y, G x y → f x ≤ g y) →
      (∑ x, r x * f x) ≤ ∑ y, c y * g y := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro f g hcard hf hg hfg
      let S : Finset X := Finset.univ.filter (fun x => 0 < f x)
      by_cases hS : S.Nonempty
      · obtain ⟨a, ha, hmin⟩ := S.exists_min_image f hS
        let δ : ℝ := f a
        have hδ : 0 < δ := (Finset.mem_filter.mp ha).2
        let N : Finset X := neighbors G S
        let f' : X → ℝ := fun x => f x - if x ∈ S then δ else 0
        let g' : X → ℝ := fun y => g y - if y ∈ N then δ else 0
        have hf' (x : X) : 0 ≤ f' x := by
          by_cases hx : x ∈ S
          · simpa only [f', ite_eq_left hx] using sub_nonneg.mpr (hmin x hx)
          · simpa only [f', ite_eq_right hx, sub_zero] using hf x
        have hg' (y : X) : 0 ≤ g' y := by
          by_cases hy : y ∈ N
          · obtain ⟨x, hx, hxy⟩ := mem_neighbors.mp hy
            have hδy : δ ≤ g y := (hmin x hx).trans (hfg x y hxy)
            simpa only [g', ite_eq_left hy] using sub_nonneg.mpr hδy
          · simpa only [g', ite_eq_right hy, sub_zero] using hg y
        have hfg' (x y : X) (hxy : G x y) : f' x ≤ g' y := by
          by_cases hx : x ∈ S
          · have hy : y ∈ N := mem_neighbors.mpr ⟨x, hx, hxy⟩
            simpa only [f', g', ite_eq_left hx, ite_eq_left hy] using sub_le_sub_right (hfg x y hxy) δ
          · have hfx : f x = 0 := le_antisymm
              (le_of_not_gt (fun h => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))) (hf x)
            simpa only [f', ite_eq_right hx, hfx, sub_zero] using hg' y
        let S' : Finset X := Finset.univ.filter (fun x => 0 < f' x)
        have hsub : S' ⊆ S := by
          intro x hx
          have hle : f' x ≤ f x := by
            apply sub_le_self
            split <;> positivity
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ((Finset.mem_filter.mp hx).2).trans_le hle⟩
        have hstrict : S' ⊂ S := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, ?_⟩
          intro heq
          have ha' : a ∈ S' := heq.symm ▸ ha
          have hpos := (Finset.mem_filter.mp ha').2
          simp only [f', ite_eq_left ha, δ, sub_self] at hpos
          exact lt_irrefl _ hpos
        have hlt : S'.card < n := (Finset.card_lt_card hstrict).trans_eq hcard
        have hrec := ih S'.card hlt f' g' rfl hf' hg' hfg'
        have hsumf : (∑ x, r x * f' x) =
            (∑ x, r x * f x) - δ * ∑ x ∈ S, r x :=
          sum_weight_sub_indicator r f S δ
        have hsumg : (∑ y, c y * g' y) =
            (∑ y, c y * g y) - δ * ∑ y ∈ N, c y :=
          sum_weight_sub_indicator c g N δ
        rw [hsumf, hsumg] at hrec
        have hlevel := mul_le_mul_of_nonneg_left (hHall S) hδ.le
        change δ * (∑ x ∈ S, r x) ≤ δ * ∑ y ∈ N, c y at hlevel
        linarith
      · have hl : (∑ x, r x * f x) ≤ 0 := by
          apply Finset.sum_nonpos
          intro x _
          apply mul_nonpos_of_nonneg_of_nonpos (hr x)
          exact le_of_not_gt (fun hx => hS ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩)
        exact hl.trans (Finset.sum_nonneg fun y _ => mul_nonneg (hc y) (hg y))
  exact aux _ f g rfl hf hg hfg

/-- With equal total masses, the Hall criterion supplies the full dual
inequality for arbitrary real row and column potentials. -/
theorem hall_dual_nonneg (G : X → X → Prop) {r c : X → ℝ}
    (hr : ∀ x, 0 ≤ r x) (hc : ∀ y, 0 ≤ c y)
    (hMass : (∑ x, r x) = ∑ y, c y)
    (hHall : ∀ S : Finset X, (∑ x ∈ S, r x) ≤ ∑ y ∈ neighbors G S, c y)
    {p q : X → ℝ} (hpq : ∀ x y, G x y → 0 ≤ p x + q y) :
    0 ≤ (∑ x, r x * p x) + ∑ y, c y * q y := by
  classical
  obtain ⟨C, hC⟩ := ((Set.finite_range p).union (Set.finite_range (fun y => -q y))).bddAbove
  have hf (x : X) : 0 ≤ C - p x :=
    sub_nonneg.mpr (hC (Set.mem_union_left _ (Set.mem_range_self x)))
  have hg (y : X) : 0 ≤ C + q y := by
    have h := hC (Set.mem_union_right _ (Set.mem_range_self y))
    linarith
  have hfg (x y : X) (hxy : G x y) : C - p x ≤ C + q y := by
    linarith [hpq x y hxy]
  have h := hall_weighted_sum_le G hr hc hHall hf hg hfg
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul] at h
  rw [hMass] at h
  linarith

end SingletonTransfer.WeightedKernel
