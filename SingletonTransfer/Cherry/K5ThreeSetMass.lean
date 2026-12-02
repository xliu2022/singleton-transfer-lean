module

public import SingletonTransfer.Cherry.K5Averaging

/-! The sharp three-set mass inequalities behind the two classes of holes. -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Cherry.K5Averaging

open Finset WeightedKernel Palette
open scoped BigOperators

universe u
attribute [local instance] Classical.propDecidable
variable {X : Type u} [Fintype X]

theorem mass_inter_lower {μ : X → ℝ} (hμ : IsProbabilityWeight μ) (S T : Finset X) :
    mass μ S + mass μ T - 1 ≤ mass μ (S ∩ T) := by
  have he := Finset.sum_union_inter (s₁ := S) (s₂ := T) (f := μ)
  change mass μ (S ∪ T) + mass μ (S ∩ T) = mass μ S + mass μ T at he
  have hle := mass_le_one hμ (S ∪ T)
  linarith only [he, hle]

theorem mass_inter_union_lower {μ : X → ℝ} (hμ : IsProbabilityWeight μ)
    (N S T : Finset X) :
    mass μ N + mass μ S + mass μ T - 1 - mass μ (S ∩ T) ≤ mass μ (N ∩ (S ∪ T)) := by
  have he := Finset.sum_union_inter (s₁ := S) (s₂ := T) (f := μ)
  change mass μ (S ∪ T) + mass μ (S ∩ T) = mass μ S + mass μ T at he
  have hle := mass_inter_lower hμ N (S ∪ T)
  linarith only [he, hle]

theorem three_mass_le_intersections {μ : X → ℝ} (hμ : IsProbabilityWeight μ)
    (S T U : Finset X) :
    mass μ S + mass μ T + mass μ U ≤
      1 + mass μ (S ∩ T) + mass μ (S ∩ U) + mass μ (T ∩ U) := by
  have hp (x : X) : indicator S x + indicator T x + indicator U x ≤
      1 + indicator (S ∩ T) x + indicator (S ∩ U) x + indicator (T ∩ U) x := by
    by_cases hS : x ∈ S <;> by_cases hT : x ∈ T <;> by_cases hU : x ∈ U <;>
      simp only [indicator, mem_inter, hS, hT, hU, and_self, false_and, and_false,
        ite_true, ite_false] <;> norm_num
  have h := mean_mono hμ.1 hp
  simpa only [mean_add, mean_const hμ, mean_indicator] using h

theorem two_avoiding_wide_set_intersect {μ : X → ℝ} (hμ : IsProbabilityWeight μ)
    (S T U : Finset X) {ε : ℝ}
    (hS : 1/3+ε ≤ mass μ S) (hT : 1/3+ε ≤ mass μ T) (hU : 1/3+ε ≤ mass μ U)
    (hSU : mass μ (S ∩ U) < ε) (hTU : mass μ (T ∩ U) < ε) :
    ε < mass μ (S ∩ T) := by
  have h := three_mass_le_intersections hμ S T U
  linarith only [h, hS, hT, hU, hSU, hTU]

theorem some_pair_of_three_wide_intersects {μ : X → ℝ} (hμ : IsProbabilityWeight μ)
    (S T U : Finset X) {ε : ℝ}
    (hS : 1/3+ε ≤ mass μ S) (hT : 1/3+ε ≤ mass μ T) (hU : 1/3+ε ≤ mass μ U) :
    ε ≤ mass μ (S ∩ T) ∨ ε ≤ mass μ (S ∩ U) ∨ ε ≤ mass μ (T ∩ U) := by
  by_contra hn
  push Not at hn
  exact (not_lt_of_ge (two_avoiding_wide_set_intersect hμ S T U hS hT hU hn.2.1 hn.2.2).le) hn.1

theorem wide_neighbourhood_meets_union {μ : X → ℝ} (hμ : IsProbabilityWeight μ)
    (N S T : Finset X) {ε : ℝ}
    (hN : 1/3+ε ≤ mass μ N) (hS : 1/3+ε ≤ mass μ S) (hT : 1/3+ε ≤ mass μ T)
    (hST : mass μ (S ∩ T) < ε) : 2*ε < mass μ (N ∩ (S ∪ T)) := by
  have h := mass_inter_union_lower hμ N S T
  linarith only [h, hN, hS, hT, hST]

end SingletonTransfer.Cherry.K5Averaging
