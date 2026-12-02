module

public import SingletonTransfer.Weighted.RootPartitionFibers

/-! A finite root sum when at most one regular label has a large section. -/

@[expose] public section

namespace SingletonTransfer

open Finset
open scoped BigOperators

universe u
variable {R : Type u} [Fintype R] [DecidableEq R]

theorem sum_le_of_one_large_regular_label (p : R → ℝ) (L : Finset R) {s a : ℝ}
    (hs : 0 ≤ s) (ha : 0 ≤ a) (hp : ∀ l, p l ≤ s)
    (hfew : (L.filter (fun l => a < p l)).card ≤ 1) :
    (∑ l, p l) ≤ ((Lᶜ).card : ℝ)*s+s+(Fintype.card R : ℝ)*a := by
  classical
  let B := L.filter (fun l => a < p l)
  have hpoint (l : R) : p l ≤ (if l ∈ Lᶜ then s else 0)+(if l ∈ B then s else 0)+a := by
    by_cases hl : l ∈ L
    · have hln : l ∉ Lᶜ := by simpa only [mem_compl,not_not] using hl
      rw [ite_eq_right hln]
      by_cases hb : l ∈ B
      · rw [ite_eq_left hb]
        linarith only [hp l,ha]
      · rw [ite_eq_right hb]
        have hp' : p l ≤ a := by
          by_contra hn
          exact hb (mem_filter.mpr ⟨hl,lt_of_not_ge hn⟩)
        simpa only [zero_add] using hp'
    · have hlc : l ∈ Lᶜ := mem_compl.mpr hl
      have hlB : l ∉ B := fun hh => hl (mem_filter.mp hh).1
      rw [ite_eq_left hlc,ite_eq_right hlB]
      linarith only [hp l,ha]
  have hh := Finset.sum_le_sum (s := (univ : Finset R)) (fun l _ => hpoint l)
  simp only [Finset.sum_add_distrib,sum_ite_mem,univ_inter,sum_const,card_univ,nsmul_eq_mul] at hh
  have hc : (B.card : ℝ) ≤ 1 := by exact_mod_cast hfew
  have hm := mul_le_mul_of_nonneg_right hc hs
  linarith only [hh,hm]

end SingletonTransfer
