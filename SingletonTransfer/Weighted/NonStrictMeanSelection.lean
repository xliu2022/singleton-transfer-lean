module

public import SingletonTransfer.Weighted.AlignedSampling

/-! A non-strict mean bound has an actual positive-weight witness. -/

@[expose] public section

namespace SingletonTransfer.WeightedKernel

open scoped BigOperators
universe u
variable {X : Type u} [Fintype X]

theorem exists_pos_weight_of_mean_le {μ g : X → ℝ} {c : ℝ}
    (hμ : Palette.IsProbabilityWeight μ) (hmean : mean μ g ≤ c) :
    ∃ x, 0 < μ x ∧ g x ≤ c := by
  by_contra hn
  push Not at hn
  have hex : ∃ x, 0 < μ x := by
    by_contra hx
    push Not at hx
    have h := Finset.sum_le_sum (s := Finset.univ) (fun x _ => hx x)
    rw [hμ.2] at h
    norm_num only [Finset.sum_const_zero] at h
  obtain ⟨x,hx⟩ := hex
  have hpoint y : μ y * c ≤ μ y * g y := by
    by_cases hy : μ y = 0
    · simp only [hy, zero_mul, le_refl]
    · exact mul_le_mul_of_nonneg_left
        (hn y (lt_of_le_of_ne (hμ.1 y) (Ne.symm hy))).le (hμ.1 y)
  have hstrict : mean μ (fun _ => c) < mean μ g :=
    Finset.sum_lt_sum (fun y _ => hpoint y)
      ⟨x, Finset.mem_univ x, mul_lt_mul_of_pos_left (hn x hx) hx⟩
  rw [mean_const hμ] at hstrict
  exact (not_lt_of_ge hmean) hstrict

end SingletonTransfer.WeightedKernel
