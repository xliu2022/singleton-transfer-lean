module

public import SingletonTransfer.Constructions.RootCoordinateDegrees
public import SingletonTransfer.Constructions.RootCapacity
public import SingletonTransfer.Palette.CoordinateDegreeWeights
public import SingletonTransfer.Transforms.TernaryDegreeBounds

/-!
# Exact coordinate-degree capacity of the ternary root construction

For arbitrary root weights, a largest root and a least supported data
coordinate bound the objective by the two scalar degree expressions.
Their minimum is at most Phi. Conversely, an optimal data weighting and
the proved scalar crossing give an actual weighting of the root palette
whose supported coordinate degrees are all at least Phi.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Palette

open scoped BigOperators

universe u

variable {q : ℕ} {V : Type u} [Fintype V]

attribute [local instance] Classical.propDecidable

/-- Every genuine supported degree bound on the root palette is at most
the polynomial transform of the data palette's degree capacity. -/
theorem CoordinateDegreeAtLeast.rootExtension_le_phi
    (P : Palette 3 V) (hq : 5 ≤ q) {w : V ⊕ Fin q → ℝ}
    (hw : IsProbabilityWeight w) {d : ℝ} (hd1 : d ≤ 1)
    (hd : (P.rootExtension q).CoordinateDegreeAtLeast w d) :
    d ≤ phi q 3 (coordinateDegreeCapacity P) := by
  classical
  let S : ℝ := ∑ r : Fin q, w (Sum.inr r)
  let T : ℝ := ∑ x : V, w (Sum.inl x)
  let S₂ : ℝ := ∑ r : Fin q, w (Sum.inr r) ^ 2
  have hqpos : 0 < q := by omega
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hqpos
  have hS0 : 0 ≤ S := Finset.sum_nonneg (fun r _ => hw.1 (Sum.inr r))
  have hT0 : 0 ≤ T := Finset.sum_nonneg (fun x _ => hw.1 (Sum.inl x))
  have htotal : T + S = 1 := by
    simpa only [T, S, Fintype.sum_sum_type] using hw.2
  have hS : S ∈ Set.Icc (0 : ℝ) 1 := ⟨hS0, by linarith⟩
  have hT : T = 1 - S := by linarith
  have hsecond : S ^ 2 / (q : ℝ) ≤ S₂ := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin q))
      (fun _ => (1 : ℝ)) (fun r => w (Sum.inr r))
    have h' : S ^ 2 ≤ (q : ℝ) * S₂ := by
      simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one, S, S₂] using h
    exact (div_le_iff₀ hqR).mpr (by simpa only [mul_comm] using h')
  have hroot : d ≤ ternaryRootDegree q S := by
    by_cases hSpos : 0 < S
    · obtain ⟨r, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin q))
        (fun r => w (Sum.inr r)) ⟨⟨0, hqpos⟩, Finset.mem_univ _⟩
      have hsum : S ≤ (q : ℝ) * w (Sum.inr r) := by
        calc
          S ≤ ∑ _b : Fin q, w (Sum.inr r) :=
            Finset.sum_le_sum (fun b hb => hmax b hb)
          _ = _ := by simp
      have hrpos : 0 < w (Sum.inr r) := by nlinarith
      have havg : S / (q : ℝ) ≤ w (Sum.inr r) :=
        (div_le_iff₀ hqR).mpr (by simpa only [mul_comm] using hsum)
      have hself : w (Sum.inr r) ^ 2 ≤ S₂ :=
        Finset.single_le_sum (fun b _ => sq_nonneg (w (Sum.inr b))) (Finset.mem_univ r)
      have hdeg := hd (0 : Fin 3) (Sum.inr r) hrpos
      rw [conditionalDegree_rootExtension_root P hw] at hdeg
      exact hdeg.trans (unequal_root_degree_le_ternaryRootDegree q hq hS
        ⟨hw.1 _, hw.le_one _⟩ havg hsecond hself)
    · have hSzero : S = 0 := (le_of_not_gt hSpos).antisymm hS0
      simpa only [hSzero, ternaryRootDegree, mul_zero, zero_div, sub_zero,
        zero_pow (by decide : 2 ≠ 0)] using hd1
  have hdata : d ≤ ternaryDataDegree q (coordinateDegreeCapacity P) S := by
    by_cases hTpos : 0 < T
    · let μ : V → ℝ := fun x => w (Sum.inl x) / T
      have hμ : IsProbabilityWeight μ := by
        constructor
        · intro x
          exact div_nonneg (hw.1 _) hT0
        · change (∑ x, w (Sum.inl x) / T) = 1
          simp_rw [div_eq_mul_inv]
          rw [← Finset.sum_mul]
          exact mul_inv_cancel₀ hTpos.ne'
      obtain ⟨s, x, hx, hleast⟩ := exists_conditionalDegree_le_capacity P (by decide) hμ
      have hxpos : 0 < w (Sum.inl x) := by
        by_contra hnot
        have hxzero : w (Sum.inl x) = 0 := (le_of_not_gt hnot).antisymm (hw.1 _)
        simp only [μ, hxzero, zero_div, lt_self_iff_false] at hx
      have hscale : w ∘ Sum.inl = fun x => T * μ x := by
        funext x
        exact (mul_div_cancel₀ _ hTpos.ne').symm
      have hdeg := hd s (Sum.inl x) hxpos
      rw [conditionalDegree_rootExtension_data P hw, hscale, conditionalDegree_smul] at hdeg
      have hscaled := mul_le_mul_of_nonneg_left hleast (sq_nonneg T)
      change d ≤ 1 - T ^ 2 - S₂ + T ^ 2 * conditionalDegree P μ s x at hdeg
      unfold ternaryDataDegree
      rw [← hT]
      nlinarith only [hdeg, hscaled, hsecond]
    · have hTzero : T = 0 := (le_of_not_gt hTpos).antisymm hT0
      have hSone : S = 1 := by linarith
      have hgap := ternaryDegreeGap_one_pos q hq (coordinateDegreeCapacity P)
      rw [ternaryDegreeGap_eq q hqpos] at hgap
      rw [hSone] at hroot ⊢
      linarith only [hroot, hgap]
  exact (le_min hroot hdata).trans (ternary_min_degree_le_phi q hqpos _ hS)

theorem coordinateDegreeCapacity_rootExtension_le_phi
    (P : Palette 3 V) (hq : 5 ≤ q) :
    coordinateDegreeCapacity (P.rootExtension q) ≤ phi q 3 (coordinateDegreeCapacity P) := by
  apply coordinateDegreeCapacity_le _ (phi_nonneg q 3 (coordinateDegreeCapacity_nonneg P))
  intro z hz
  have h := (mem_coordinateDegreeFeasible_iff (P.rootExtension q) z.1 z.2).mp hz
  exact CoordinateDegreeAtLeast.rootExtension_le_phi P hq h.1 h.2.1.2 h.2.2

/-- The balanced root weighting realizes the scalar transform of any
supported data-degree lower bound at its crossing. -/
theorem CoordinateDegreeAtLeast.rootWeight_balance
    (P : Palette 3 V) (hq : 5 ≤ q) {μ : V → ℝ} (hμ : IsProbabilityWeight μ)
    {a S : ℝ} (hdeg : P.CoordinateDegreeAtLeast μ a)
    (hS : S ∈ Set.Icc (0 : ℝ) 1)
    (hroot : ternaryRootDegree q S = phi q 3 a)
    (hdata : ternaryDataDegree q a S = phi q 3 a) :
    (P.rootExtension q).CoordinateDegreeAtLeast (rootWeight q S μ) (phi q 3 a) := by
  classical
  have hqpos : 0 < q := by omega
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hqpos.ne'
  have hw := isProbabilityWeight_rootWeight q hqpos hS hμ
  have hT : (∑ x : V, rootWeight q S μ (Sum.inl x)) = 1 - S := by
    simp only [rootWeight, Sum.elim_inl, ← Finset.mul_sum, hμ.2, mul_one]
  have hsecond : (∑ r : Fin q, rootWeight q S μ (Sum.inr r) ^ 2) = S ^ 2 / (q : ℝ) := by
    simp only [rootWeight, Sum.elim_inr, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
  intro s x hx
  cases x with
  | inl x =>
    have hxμ : 0 < μ x := by
      have hxne : μ x ≠ 0 := by
        intro he
        simp only [rootWeight, Sum.elim_inl, he, mul_zero, lt_self_iff_false] at hx
      exact lt_of_le_of_ne (hμ.1 x) (Ne.symm hxne)
    have hformula := conditionalDegree_rootExtension_data P hw s x
    rw [hT, hsecond] at hformula
    change conditionalDegree (P.rootExtension q) (rootWeight q S μ) s (Sum.inl x) =
      1 - (1 - S) ^ 2 - S ^ 2 / (q : ℝ) +
        conditionalDegree P (fun x => (1 - S) * μ x) s x at hformula
    rw [conditionalDegree_smul] at hformula
    have hscaled := mul_le_mul_of_nonneg_left (hdeg s x hxμ) (sq_nonneg (1 - S))
    unfold ternaryDataDegree at hdata
    nlinarith only [hformula, hscaled, hdata]
  | inr r =>
    rw [conditionalDegree_rootExtension_root P hw, hsecond]
    simp only [rootWeight, Sum.elim_inr]
    rw [← hroot]
    apply le_of_eq
    unfold ternaryRootDegree
    field_simp
    ring

/-- Phi is exactly the attained supported-coordinate degree capacity of
the actual ternary root palette. -/
theorem coordinateDegreeCapacity_rootExtension_eq_phi [Nonempty V]
    (P : Palette 3 V) (hq : 5 ≤ q) :
    coordinateDegreeCapacity (P.rootExtension q) = phi q 3 (coordinateDegreeCapacity P) := by
  apply le_antisymm (coordinateDegreeCapacity_rootExtension_le_phi P hq)
  obtain ⟨μ, hμ, hdeg⟩ := exists_coordinateDegreeAtLeast_capacity P
  obtain ⟨S, hS, _, _, hroot, hdata⟩ :=
    exists_ternary_degree_balance q hq (coordinateDegreeCapacity_le_one P)
  have hconstructed := CoordinateDegreeAtLeast.rootWeight_balance P hq hμ hdeg hS hroot hdata
  exact CoordinateDegreeAtLeast.le_capacity_of_probabilityWeight (P.rootExtension q)
    (by decide) (isProbabilityWeight_rootWeight q (by omega) hS hμ) hconstructed

end SingletonTransfer.Palette
