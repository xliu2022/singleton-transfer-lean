module

public import SingletonTransfer.Weighted.SetSections

/-!
# Uniform section bounds at an unlabelled color

Primary root sections carry disjoint probability mass. A high section
with no shadow neighbor of the given color consumes a fixed amount of
the small missing-shadow mass. All other primary sections are bounded
by cross-independence. This controls every color, not merely almost all
colors with respect to the factor weight.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.WeightedKernel

open scoped BigOperators

universe u v
variable {V : Type u} [Fintype V] {Z : Type v} [Fintype Z]

attribute [local instance] Classical.propDecidable

theorem sum_sections_at_star_le {μ : V → ℝ}
    (hμ : Palette.IsProbabilityWeight μ) (adj : V → V → Prop)
    (p : Z → V → ℝ) (hp : ∀ z x, 0 ≤ p z x) (htotal : ∀ x, ∑ z, p z x ≤ 1)
    (L : Finset Z) (H : Z → Finset V) {q b ℓ τ r : ℝ}
    (hq : (Fintype.card Z : ℝ) ≤ q) (hℓ : 0 < ℓ) (hτ : 0 < τ) (hr : 0 ≤ r)
    (hhigh : ∀ z ∈ L, ℓ ≤ mean μ (fun a => if a ∈ H z then p z a else 0))
    (hthreshold : ∀ z a, a ∈ H z → τ < p z a)
    (hcross : ∀ z x y, adj x y → p z x * p z y ≤ r ^ 2)
    (x : V) (hstar : ∀ z, p z x ≤ r)
    (hmissing : mass μ (Finset.univ.filter fun y => ¬ adj x y) ≤ b) :
    (∑ z, p z x) ≤ ((Fintype.card Z : ℝ) - L.card) * r +
      q * (r ^ 2 / τ) + (b / ℓ) * r := by
  classical
  let B := L.filter fun z => ∀ a ∈ H z, ¬ adj x a
  have hBL : B ⊆ L := Finset.filter_subset _ _
  have hmask (a : V) : (∑ z ∈ B, if a ∈ H z then p z a else 0) ≤
      if ¬ adj x a then 1 else 0 := by
    by_cases ha : adj x a
    · rw [ite_eq_right (not_not.mpr ha)]
      apply le_of_eq
      apply Finset.sum_eq_zero
      intro z hz
      have hz' := (Finset.mem_filter.mp hz).2
      rw [ite_eq_right (fun h => hz' a h ha)]
    · rw [ite_eq_left ha]
      calc
        _ ≤ ∑ z ∈ B, p z a := Finset.sum_le_sum fun z _ => by
          split_ifs <;> first | exact le_rfl | exact hp z a
        _ ≤ ∑ z, p z a := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ _) (fun z _ _ => hp z a)
        _ ≤ 1 := htotal a
  have hBmass : (B.card : ℝ) * ℓ ≤ b := by
    calc
      _ = ∑ _z ∈ B, ℓ := by simp
      _ ≤ ∑ z ∈ B, mean μ (fun a => if a ∈ H z then p z a else 0) :=
        Finset.sum_le_sum fun z hz => hhigh z (hBL hz)
      _ = ∑ a, μ a * (∑ z ∈ B, if a ∈ H z then p z a else 0) := by
        simp only [mean, Finset.mul_sum]
        rw [Finset.sum_comm]
      _ ≤ ∑ a, μ a * (if ¬ adj x a then 1 else 0) :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hmask a) (hμ.1 a)
      _ = mass μ (Finset.univ.filter fun a => ¬ adj x a) := by
        simp only [mass, Finset.sum_filter, mul_ite, mul_one, mul_zero]
      _ ≤ b := hmissing
  have hBcount : (B.card : ℝ) ≤ b / ℓ := (le_div_iff₀ hℓ).mpr hBmass
  have hgood (z : Z) (hz : z ∈ L) (hzB : z ∉ B) : p z x ≤ r ^ 2 / τ := by
    have hex : ∃ a ∈ H z, adj x a := by
      by_contra! hn
      exact hzB (Finset.mem_filter.mpr ⟨hz, hn⟩)
    obtain ⟨a, ha, hadj⟩ := hex
    apply (le_div_iff₀ hτ).mpr
    have hmul := mul_le_mul_of_nonneg_left (hthreshold z a ha).le (hp z x)
    exact hmul.trans (hcross z x a hadj)
  have hpoint (z : Z) : p z x ≤
      (if z ∉ L then r else 0) + (if z ∈ B then r else 0) +
        (if z ∈ L then r ^ 2 / τ else 0) := by
    by_cases hz : z ∈ L
    · by_cases hzB : z ∈ B
      · simp only [hz, not_true_eq_false, ite_false, hzB, ite_true, zero_add]
        exact (hstar z).trans (le_add_of_nonneg_right (div_nonneg (sq_nonneg r) hτ.le))
      · simpa only [hz, not_true_eq_false, ite_false, hzB, ite_true, zero_add] using
          hgood z hz hzB
    · have hzB : z ∉ B := fun hh => hz (hBL hh)
      simpa only [hz, not_false_eq_true, ite_true, hzB, ite_false, add_zero] using hstar z
  have hLc : (L.card : ℝ) ≤ q := (Nat.cast_le.mpr (Finset.card_le_univ L)).trans hq
  calc
    _ ≤ ∑ z, ((if z ∉ L then r else 0) + (if z ∈ B then r else 0) +
      (if z ∈ L then r ^ 2 / τ else 0)) := Finset.sum_le_sum fun z _ => hpoint z
    _ = ((Fintype.card Z : ℝ) - L.card) * r + (B.card : ℝ) * r +
        (L.card : ℝ) * (r ^ 2 / τ) := by
      simp only [Finset.sum_add_distrib, ← Finset.mem_compl (s := L),
        Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
        Finset.card_compl, Nat.cast_sub (Finset.card_le_univ L)]
    _ ≤ ((Fintype.card Z : ℝ) - L.card) * r + (b / ℓ) * r + q * (r ^ 2 / τ) :=
      add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right hBcount hr))
        (mul_le_mul_of_nonneg_right hLc (div_nonneg (sq_nonneg r) hτ.le))
    _ = _ := by ring

end SingletonTransfer.WeightedKernel
