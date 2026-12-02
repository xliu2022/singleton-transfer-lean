module

public import SingletonTransfer.Weighted.TransportDual
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Finite nonnegative transport from the weighted Hall criterion

The normalized row and column masses belong to the convex hull of the actual
allowed edge-incidence vectors. Otherwise a separating linear functional
contradicts the proved weighted Hall dual inequality. Convex-combination
coefficients then give a nonnegative matrix with the required exact marginals.
The zero-mass and empty-type cases are included.
-/

@[expose] public section

namespace SingletonTransfer.WeightedKernel

open scoped BigOperators

attribute [local instance] Classical.propDecidable

universe u
variable {X : Type u}

private noncomputable def transportEdge (p : X × X) : X ⊕ X → ℝ := by
  classical
  exact Sum.elim (fun x => if x = p.1 then 1 else 0)
    (fun y => if y = p.2 then 1 else 0)

private theorem transportEdge_eq_single (x y : X) :
    transportEdge (x, y) = (Pi.single (Sum.inl x : X ⊕ X) (1 : ℝ) : X ⊕ X → ℝ) +
      Pi.single (Sum.inr y) (1 : ℝ) := by
  classical
  funext z
  cases z <;> simp [transportEdge, Pi.single_apply, eq_comm]

private theorem transportEdge_injective : Function.Injective (transportEdge (X := X)) := by
  classical
  intro p q h
  have hx : p.1 = q.1 := by
    by_contra hn
    have hh := congrFun h (Sum.inl p.1)
    simp [transportEdge, hn] at hh
  have hy : p.2 = q.2 := by
    by_contra hn
    have hh := congrFun h (Sum.inr p.2)
    simp [transportEdge, hn] at hh
  exact Prod.ext hx hy

variable [Fintype X]

private noncomputable def transportEdges (G : X → X → Prop) : Finset (X × X) := by
  classical
  exact Finset.univ.filter (fun p => G p.1 p.2)

private noncomputable def transportPoints (G : X → X → Prop) : Finset (X ⊕ X → ℝ) := by
  classical
  exact (transportEdges G).image transportEdge

private theorem mem_transportPoints (G : X → X → Prop) {x y : X} (h : G x y) :
    transportEdge (x, y) ∈ transportPoints G := by
  classical
  exact Finset.mem_image.mpr ⟨(x, y), by simp [transportEdges, h], rfl⟩

private theorem sum_transportPoints_row (G : X → X → Prop) (w : (X ⊕ X → ℝ) → ℝ)
    (x : X) :
    (∑ z ∈ transportPoints G, w z * z (Sum.inl x)) =
      ∑ y, if G x y then w (transportEdge (x, y)) else 0 := by
  classical
  rw [transportPoints, Finset.sum_image (fun _ _ _ _ h => transportEdge_injective h)]
  simp only [transportEdges, Finset.sum_filter, Fintype.sum_prod_type, transportEdge,
    Sum.elim_inl]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  calc
    _ = ∑ a : X, if a = x then
        (if G a y then w (transportEdge (a, y)) else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      by_cases ha : a = x
      · subst a
        simp [transportEdge]
      · simp [ha, Ne.symm ha]
    _ = _ := by simp [transportEdge]

private theorem sum_transportPoints_column (G : X → X → Prop) (w : (X ⊕ X → ℝ) → ℝ)
    (y : X) :
    (∑ z ∈ transportPoints G, w z * z (Sum.inr y)) =
      ∑ x, if G x y then w (transportEdge (x, y)) else 0 := by
  classical
  rw [transportPoints, Finset.sum_image (fun _ _ _ _ h => transportEdge_injective h)]
  simp only [transportEdges, Finset.sum_filter, Fintype.sum_prod_type, transportEdge,
    Sum.elim_inr]
  apply Finset.sum_congr rfl
  intro x _
  calc
    _ = ∑ a : X, if a = y then
        (if G x a then w (transportEdge (x, a)) else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      by_cases ha : a = y
      · subst a
        simp [transportEdge]
      · simp [ha, Ne.symm ha]
    _ = _ := by simp [transportEdge]

private theorem map_transportVector (f : StrongDual ℝ (X ⊕ X → ℝ)) (r c : X → ℝ) :
    f (Sum.elim r c) =
      (∑ x, r x * f (Pi.single (Sum.inl x) (1 : ℝ))) +
        ∑ y, c y * f (Pi.single (Sum.inr y) (1 : ℝ)) := by
  classical
  have h : Sum.elim r c =
      ∑ i : X ⊕ X, (Sum.elim r c i) • Pi.single i (1 : ℝ) := by
    funext i
    simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  rw [h, map_sum, Fintype.sum_sum_type]
  simp only [map_smul, smul_eq_mul, Sum.elim_inl, Sum.elim_inr]

/-- Finite transport exists whenever every nonnegative edge potential has
nonnegative pairing with the proposed row and column masses. -/
theorem exists_transport_of_dual (G : X → X → Prop) {r c : X → ℝ}
    (hr : ∀ x, 0 ≤ r x) (hc : ∀ y, 0 ≤ c y)
    (hMass : (∑ x, r x) = ∑ y, c y)
    (hdual : ∀ p q : X → ℝ, (∀ x y, G x y → 0 ≤ p x + q y) →
      0 ≤ (∑ x, r x * p x) + ∑ y, c y * q y) :
    ∃ T : X → X → ℝ, (∀ x y, 0 ≤ T x y) ∧ Supported G T ∧
      (∀ x, ∑ y, T x y = r x) ∧ ∀ y, ∑ x, T x y = c y := by
  classical
  by_cases hzero : (∑ x, r x) = 0
  · have hrzero (x : X) : r x = 0 := by
      have hle := Finset.single_le_sum (fun z _ => hr z) (Finset.mem_univ x)
      rw [hzero] at hle
      exact le_antisymm hle (hr x)
    have hczero (y : X) : c y = 0 := by
      have hle := Finset.single_le_sum (fun z _ => hc z) (Finset.mem_univ y)
      rw [← hMass, hzero] at hle
      exact le_antisymm hle (hc y)
    exact ⟨fun _ _ => 0, fun _ _ => le_rfl, fun _ _ _ => rfl,
      (fun x => by simp [hrzero x]), fun y => by simp [hczero y]⟩
  let M : ℝ := ∑ x, r x
  have hM : 0 < M := lt_of_le_of_ne (Finset.sum_nonneg fun x _ => hr x) (Ne.symm hzero)
  let z : X ⊕ X → ℝ := Sum.elim r c
  let b : X ⊕ X → ℝ := (1 / M) • z
  have hb : b ∈ convexHull ℝ (transportPoints G : Set (X ⊕ X → ℝ)) := by
    by_contra hn
    obtain ⟨f, a, hf, hfb⟩ := geometric_hahn_banach_closed_point
      (convex_convexHull ℝ (transportPoints G : Set (X ⊕ X → ℝ)))
      ((transportPoints G).finite_toSet.isClosed_convexHull ℝ) hn
    let p : X → ℝ := fun x => a - f (Pi.single (Sum.inl x) (1 : ℝ))
    let q : X → ℝ := fun y => -f (Pi.single (Sum.inr y) (1 : ℝ))
    have hpq : ∀ x y, G x y → 0 ≤ p x + q y := by
      intro x y hxy
      have h := hf (transportEdge (x, y))
        (subset_convexHull ℝ _ (mem_transportPoints G hxy))
      rw [transportEdge_eq_single, map_add] at h
      dsimp [p, q]
      linarith
    have hd := hdual p q hpq
    have hscale : f b = f z / M := by
      simp [b, map_smul, smul_eq_mul, div_eq_mul_inv, mul_comm]
    rw [hscale] at hfb
    have hstrict : a * M < f z := (lt_div_iff₀ hM).mp hfb
    rw [show f z = _ from map_transportVector f r c] at hstrict
    dsimp [p, q] at hd
    simp_rw [mul_sub, mul_neg, Finset.sum_sub_distrib, Finset.sum_neg_distrib] at hd
    rw [← Finset.sum_mul] at hd
    change 0 ≤ M * a - _ + -_ at hd
    linarith
  obtain ⟨w, hw, _hwSum, hwvec⟩ := Finset.mem_convexHull'.mp hb
  have hrow (x : X) : (∑ y, if G x y then w (transportEdge (x, y)) else 0) = r x / M := by
    have h := congrFun hwvec (Sum.inl x)
    have he : (∑ v ∈ transportPoints G, w v * v (Sum.inl x)) = (1 / M) * r x := by
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, b, z, Sum.elim_inl] using h
    rw [sum_transportPoints_row] at he
    simpa [div_eq_mul_inv, mul_comm] using he
  have hcol (y : X) : (∑ x, if G x y then w (transportEdge (x, y)) else 0) = c y / M := by
    have h := congrFun hwvec (Sum.inr y)
    have he : (∑ v ∈ transportPoints G, w v * v (Sum.inr y)) = (1 / M) * c y := by
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, b, z, Sum.elim_inr] using h
    rw [sum_transportPoints_column] at he
    simpa [div_eq_mul_inv, mul_comm] using he
  let T : X → X → ℝ := fun x y => M * (if G x y then w (transportEdge (x, y)) else 0)
  refine ⟨T, ?_, ?_, ?_, ?_⟩
  · intro x y
    apply mul_nonneg hM.le
    by_cases hxy : G x y
    · simpa only [ite_eq_left hxy] using hw _ (mem_transportPoints G hxy)
    · simp [hxy]
  · intro x y hxy
    simp [T, hxy]
  · intro x
    change (∑ y, M * (if G x y then w (transportEdge (x, y)) else 0)) = r x
    rw [← Finset.mul_sum, hrow]
    field_simp
  · intro y
    change (∑ x, M * (if G x y then w (transportEdge (x, y)) else 0)) = c y
    rw [← Finset.mul_sum, hcol]
    field_simp

/-- The weighted Hall criterion produces an actual supported nonnegative
transport matrix with exactly the prescribed row and column sums. -/
theorem exists_transport_of_hall (G : X → X → Prop) {r c : X → ℝ}
    (hr : ∀ x, 0 ≤ r x) (hc : ∀ y, 0 ≤ c y)
    (hMass : (∑ x, r x) = ∑ y, c y)
    (hHall : ∀ S : Finset X, (∑ x ∈ S, r x) ≤ ∑ y ∈ neighbors G S, c y) :
    ∃ T : X → X → ℝ, (∀ x y, 0 ≤ T x y) ∧ Supported G T ∧
      (∀ x, ∑ y, T x y = r x) ∧ ∀ y, ∑ x, T x y = c y :=
  exists_transport_of_dual G hr hc hMass
    (fun _ _ hpq => hall_dual_nonneg G hr hc hMass hHall hpq)

end SingletonTransfer.WeightedKernel
