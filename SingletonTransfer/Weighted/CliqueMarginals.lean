module

public import SingletonTransfer.Weighted.FixedSampling
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Algebra.Group.Units.Equiv

/-!
# Exact marginals from frequent fixed-coordinate success

Finite-dimensional separation first gives a convex combination of the actual
tuple empirical distributions. Uniform cyclic coordinate shifts then give an
actual probability distribution with the prescribed marginal in every slot.
Zero vertex weights are allowed, and no fractional matching or duality
existence assertion is assumed.
-/

@[expose] public section

namespace SingletonTransfer.WeightedKernel

open scoped BigOperators

attribute [local instance] Classical.propDecidable

universe v
variable {u : ℕ} {X : Type v} [Fintype X]

/-- The empirical vertex distribution of an ordered tuple. -/
noncomputable def tupleEmpirical (t : Fin u → X) : X → ℝ :=
  (1 / (u : ℝ)) • ∑ i, Pi.single (t i) (1 : ℝ)

omit [Fintype X] in
theorem tupleEmpirical_apply (t : Fin u → X) (x : X) :
    tupleEmpirical t x = (1 / (u : ℝ)) * ∑ i, if t i = x then 1 else 0 := by
  classical
  simp [tupleEmpirical, Finset.sum_apply, Pi.single_apply, eq_comm]

private theorem map_weightVector (f : StrongDual ℝ (X → ℝ)) (μ : X → ℝ) :
    f μ = ∑ x, μ x * f (Pi.single x (1 : ℝ)) := by
  classical
  have he : μ = ∑ x, μ x • Pi.single x (1 : ℝ) := by
    funext x
    simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  conv_lhs => rw [he, map_sum]
  simp only [map_smul, smul_eq_mul]

omit [Fintype X] in
private theorem map_tupleEmpirical (f : StrongDual ℝ (X → ℝ)) (t : Fin u → X) :
    f (tupleEmpirical t) = (1 / (u : ℝ)) * ∑ i, f (Pi.single (t i) (1 : ℝ)) := by
  simp [tupleEmpirical, map_smul, map_sum, smul_eq_mul]

private theorem exists_positive_min {μ : X → ℝ} (hμ : Palette.IsProbabilityWeight μ)
    (p : X → ℝ) : ∃ x, 0 < μ x ∧ ∀ y, 0 < μ y → p x ≤ p y := by
  classical
  let S := Finset.univ.filter (fun x => 0 < μ x)
  have hs : S.Nonempty := by
    by_contra hn
    have hz (x : X) : μ x = 0 := by
      have hnot : ¬0 < μ x := by
        intro h
        exact hn ⟨x, by simp [S, h]⟩
      exact le_antisymm (not_lt.mp hnot) (hμ.1 x)
    have he := hμ.2
    simp [hz] at he
  obtain ⟨x, hx, hmin⟩ := Finset.exists_min_image S p hs
  refine ⟨x, (Finset.mem_filter.mp hx).2, ?_⟩
  intro y hy
  exact hmin y (by simp [S, hy])

/-- Fixed-coordinate success forces the prescribed vertex measure into the
convex hull of the empirical distributions of the successful tuples. -/
theorem mem_convexHull_tupleEmpirical (hu : 0 < u) {μ : X → ℝ}
    (hμ : Palette.IsProbabilityWeight μ) (C : Finset (Fin u → X))
    (i : Fin u)
    (hgood : ∀ x, 0 < μ x → 1 - 1 / (u : ℝ) < fixedSuccess μ C i x) :
    μ ∈ convexHull ℝ (Set.range (fun t : C => tupleEmpirical t.val)) := by
  classical
  have hur : (0 : ℝ) < u := Nat.cast_pos.mpr hu
  have hu1 : (1 : ℝ) ≤ u := by exact_mod_cast hu
  by_contra hn
  obtain ⟨f, a, hf, hμf⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ (Set.range (fun t : C => tupleEmpirical t.val)))
    ((Set.finite_range (fun t : C => tupleEmpirical t.val)).isClosed_convexHull ℝ) hn
  let p : X → ℝ := fun x => -f (Pi.single x (1 : ℝ))
  obtain ⟨x, hx, hmin⟩ := exists_positive_min hμ p
  let m : ℝ := p x
  let q : X → ℝ := fun y => max (p y - m) 0
  let b : ℝ := -a - m
  have hq0 (y : X) : 0 ≤ q y := le_max_right _ _
  have hqx : q x = 0 := by simp [q, m]
  have hmean : mean μ q = -f μ - m := by
    have he (y : X) : μ y * q y = μ y * (p y - m) := by
      by_cases hy : 0 < μ y
      · rw [show q y = p y - m from max_eq_left (sub_nonneg.mpr (hmin y hy))]
      · have hz : μ y = 0 := le_antisymm (not_lt.mp hy) (hμ.1 y)
        simp [hz]
    unfold mean
    simp_rw [he, mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hμ.2, one_mul]
    dsimp [p]
    simp only [mul_neg, Finset.sum_neg_distrib]
    rw [← map_weightVector f μ]
  have hmean0 : 0 ≤ mean μ q :=
    Finset.sum_nonneg fun y _ => mul_nonneg (hμ.1 y) (hq0 y)
  have hmeanlt : mean μ q < b := by rw [hmean]; dsimp [b]; linarith
  have hb : 0 < b := hmean0.trans_lt hmeanlt
  have hcost (t : Fin u → X) (ht : t ∈ C) : (u : ℝ) * b ≤ ∑ j, q (t j) := by
    have htmem : tupleEmpirical t ∈
        convexHull ℝ (Set.range (fun t : C => tupleEmpirical t.val)) :=
      subset_convexHull ℝ _ ⟨⟨t, ht⟩, rfl⟩
    have hfa := hf _ htmem
    rw [map_tupleEmpirical] at hfa
    have hp : (u : ℝ) * (-a) < ∑ j, p (t j) := by
      have hh : (∑ j, f (Pi.single (t j) (1 : ℝ))) / (u : ℝ) < a := by
        simpa [div_eq_mul_inv, mul_comm] using hfa
      have hh' := (div_lt_iff₀ hur).mp hh
      simp only [p, Finset.sum_neg_distrib]
      linarith
    have hq := Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
      (le_max_left (p (t j) - m) 0))
    change (∑ j, (p (t j) - m)) ≤ ∑ j, q (t j) at hq
    rw [Finset.sum_sub_distrib] at hq
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hq
    dsimp [b]
    nlinarith
  have hmarkov : (u : ℝ) * b * fixedSuccess μ C i x ≤
      (u - 1 : ℝ) * mean μ q := by
    calc
      (u : ℝ) * b * fixedSuccess μ C i x =
          ∑ t ∈ C, fixedWeight μ i x t * ((u : ℝ) * b) := by
        simp only [fixedSuccess, Finset.mul_sum, mul_comm]
      _ ≤ ∑ t ∈ C, fixedWeight μ i x t * ∑ j, q (t j) :=
        Finset.sum_le_sum fun t ht =>
          mul_le_mul_of_nonneg_left (hcost t ht) (fixedWeight_nonneg hμ.1 i x t)
      _ ≤ ∑ t, fixedWeight μ i x t * ∑ j, q (t j) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun t _ _ => mul_nonneg (fixedWeight_nonneg hμ.1 i x t)
            (Finset.sum_nonneg fun j _ => hq0 (t j)))
      _ = (u - 1 : ℝ) * mean μ q := by
        simpa only [Fintype.card_fin, hqx, zero_add] using
          sum_fixedWeight_mul_sum hμ i x q
  have hsuccess := mul_lt_mul_of_pos_left (hgood x hx) (mul_pos hur hb)
  have hc : (u : ℝ) * b * (1 - 1 / (u : ℝ)) = (u - 1 : ℝ) * b := by
    field_simp
  rw [hc] at hsuccess
  have hmono := mul_le_mul_of_nonneg_left hmeanlt.le (sub_nonneg.mpr hu1)
  linarith

private theorem sum_pushWeight_mul {A : Type*} {B : Type*} [Fintype A] [Fintype B]
    (f : A → B) (w : A → ℝ) (q : B → ℝ) :
    (∑ y, Palette.pushWeight f w y * q y) = ∑ x, w x * q (f x) := by
  classical
  simp only [Palette.pushWeight, Finset.sum_filter, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp [eq_comm]

/-- A convex combination of empirical distributions becomes a distribution
with the same marginal at every position by averaging cyclic shifts. -/
theorem exists_exact_marginals_of_mem_convexHull (hu : 0 < u)
    (C : Finset (Fin u → X))
    (hC : ∀ (σ : Equiv.Perm (Fin u)) t, t ∈ C → t ∘ σ ∈ C)
    {μ : X → ℝ}
    (hμ : μ ∈ convexHull ℝ (Set.range (fun t : C => tupleEmpirical t.val))) :
    ∃ ν : (Fin u → X) → ℝ, Palette.IsProbabilityWeight ν ∧
      (∀ t, t ∉ C → ν t = 0) ∧
      ∀ i x, (∑ t, if t i = x then ν t else 0) = μ x := by
  classical
  let : NeZero u := ⟨Nat.ne_of_gt hu⟩
  have hur : (0 : ℝ) < u := Nat.cast_pos.mpr hu
  rw [convexHull_range_eq_exists_affineCombination] at hμ
  obtain ⟨S, w, hw, hsum, hvec⟩ := hμ
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum] at hvec
  let a : S × Fin u → ℝ := fun z => w z.1.val / (u : ℝ)
  let rot : S × Fin u → (Fin u → X) := fun z => z.1.val.val ∘ Equiv.addRight z.2
  have ha : Palette.IsProbabilityWeight a := by
    refine ⟨fun z => div_nonneg (hw z.1.val z.1.property) hur.le, ?_⟩
    rw [Fintype.sum_prod_type]
    have he (t : S) : (∑ r : Fin u, a (t, r)) = w t.val := by
      simp only [a, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    simp_rw [he]
    exact (Finset.sum_coe_sort S w).trans hsum
  let ν := Palette.pushWeight rot a
  refine ⟨ν, ha.pushWeight rot, ?_, ?_⟩
  · intro t ht
    dsimp only [ν, Palette.pushWeight]
    apply Finset.sum_eq_zero
    intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    have hc : rot z ∈ C := hC (Equiv.addRight z.2) z.1.val.val z.1.val.property
    exact (ht (hz ▸ hc)).elim
  · intro i x
    have hrot (t : S) :
        (∑ r : Fin u, a (t, r) * (if rot (t, r) i = x then 1 else 0)) =
          w t.val * tupleEmpirical t.val.val x := by
      change (∑ r : Fin u, (w t.val / (u : ℝ)) *
        (if t.val.val (i + r) = x then 1 else 0)) = _
      rw [← Finset.mul_sum]
      have he : (∑ r : Fin u, if t.val.val (i + r) = x then (1 : ℝ) else 0) =
          ∑ j : Fin u, if t.val.val j = x then 1 else 0 := by
        apply Fintype.sum_equiv (Equiv.addLeft i)
        intro r
        rfl
      rw [he, tupleEmpirical_apply]
      ring
    calc
      (∑ t, if t i = x then ν t else 0) =
          ∑ z, a z * (if rot z i = x then 1 else 0) := by
        simpa only [mul_ite, mul_one, mul_zero] using
          sum_pushWeight_mul rot a (fun t => if t i = x then 1 else 0)
      _ = ∑ t : S, w t.val * tupleEmpirical t.val.val x := by
        rw [Fintype.sum_prod_type]
        simp_rw [hrot]
      _ = ∑ t ∈ S, w t * tupleEmpirical t.val x :=
        Finset.sum_coe_sort S (fun t => w t * tupleEmpirical t.val x)
      _ = μ x := by
        have he := congrFun hvec x
        simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using he

/-- Frequent success after fixing any one coordinate produces an actual
supported tuple distribution with exactly the prescribed marginal everywhere. -/
theorem exists_exact_marginals (hu : 0 < u) {μ : X → ℝ}
    (hμ : Palette.IsProbabilityWeight μ) (C : Finset (Fin u → X))
    (hC : ∀ (σ : Equiv.Perm (Fin u)) t, t ∈ C → t ∘ σ ∈ C)
    (i : Fin u)
    (hgood : ∀ x, 0 < μ x → 1 - 1 / (u : ℝ) < fixedSuccess μ C i x) :
    ∃ ν : (Fin u → X) → ℝ, Palette.IsProbabilityWeight ν ∧
      (∀ t, t ∉ C → ν t = 0) ∧
      ∀ j x, (∑ t, if t j = x then ν t else 0) = μ x :=
  exists_exact_marginals_of_mem_convexHull hu C hC
    (mem_convexHull_tupleEmpirical hu hμ C i hgood)

end SingletonTransfer.WeightedKernel
