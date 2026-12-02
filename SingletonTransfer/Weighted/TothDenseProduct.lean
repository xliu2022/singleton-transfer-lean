module

public import SingletonTransfer.Weighted.TothFiniteProduct
public import Mathlib.Tactic.FieldSimp

/-!
# The actual independent-set bound for products of dense finite graphs

The minimum-degree assumption is on the original finite factors. The tensor
conclusion is obtained from the proved neighborhood decomposition, without
assuming a product independence theorem.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.GraphExpansion

universe u v

section Factor

variable {X : Type u} [Fintype X] [DecidableEq X]

theorem expansion_of_min_degree {G : X → X → Prop} {r : ℝ}
    (hr : 0 < r)
    (hdeg : ∀ x, (1 - r) * Fintype.card X ≤ ((neighbors G {x}).card : ℝ)) :
    Expansion G ((1 - r) / r) := by
  classical
  intro U hind
  rcases U.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp [neighbors]
  have hsub : neighbors G {x} ⊆ neighbors G U := by
    intro y hy
    obtain ⟨z, hz, hyz⟩ := (mem_neighbors G {x} y).mp hy
    have hzx : z = x := Finset.mem_singleton.mp hz
    subst z
    exact (mem_neighbors G U y).mpr ⟨x, hx, hyz⟩
  have hn : ((neighbors G {x}).card : ℝ) ≤ (neighbors G U).card := by
    exact_mod_cast Finset.card_le_card hsub
  have ht : (U.card : ℝ) + (neighbors G U).card ≤ Fintype.card X := by
    exact_mod_cast hind.card_add_neighbors_le
  have hU : (U.card : ℝ) ≤ r * Fintype.card X := by linarith [hdeg x]
  by_cases hr1 : r ≤ 1
  · have hmult := mul_le_mul_of_nonneg_left hU (sub_nonneg.mpr hr1)
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hr).2
    nlinarith [hdeg x]
  · have hb : (1 - r) / r ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hr.le
    exact (mul_nonpos_of_nonpos_of_nonneg hb (Nat.cast_nonneg _)).trans (Nat.cast_nonneg _)

end Factor

variable {ι : Type u} {X : ι → Type v} [Fintype ι] [DecidableEq ι]
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

/-- Every independent set in any finite product has mass at most `r`.
The factors may have different finite vertex types and different orders. -/
theorem independent_dense_pi_card_le {G : ∀ i, X i → X i → Prop} {r : ℝ}
    (hr : 0 < r) (hrhalf : r ≤ 1 / 2)
    (hs : ∀ i, Std.Symm (G i))
    (hdeg : ∀ i x, (1 - r) * Fintype.card (X i) ≤
      ((neighbors (G i) {x}).card : ℝ))
    {U : Finset (∀ i, X i)} (hind : Independent (piRelation G) U) :
    (U.card : ℝ) ≤ r * Fintype.card (∀ i, X i) := by
  have hb : 1 ≤ (1 - r) / r := (le_div_iff₀ hr).2 (by linarith)
  have hbr : r * ((1 - r) / r + 1) = 1 := by field_simp; ring
  exact independent_pi_mass_le (fun i => expansion_of_min_degree hr (hdeg i)) hb hs hr.le hbr hind

end SingletonTransfer.GraphExpansion
