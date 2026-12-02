module

public import SingletonTransfer.Weighted.IndependentMarginals
public import SingletonTransfer.Weighted.CoordinateSlices

/-!
# A common assignment from high-probability local constraints

Each local event observes its actual subset of independently sampled
coordinates. The finite union bound supplies an actual simultaneous
assignment when the sum of its failure budgets is below one.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.WeightedKernel

open scoped BigOperators

universe u v w
attribute [local instance] Classical.propDecidable

variable {J : Type u} [Fintype J] [DecidableEq J]
  {X : Type v} [Fintype X] {C : Type w} [Fintype C]

/-- Actual simultaneous satisfaction from uniform local failure allowances. -/
theorem exists_assignment_of_local_mass
    (μ : J → X → ℝ) (hμ : ∀ j, Palette.IsProbabilityWeight (μ j))
    (A : C → Finset J) (R : ∀ c, Finset (A c → X)) {θ : ℝ}
    (hR : ∀ c, 1 - θ ≤ mass (piWeight (fun i : A c => μ i.val)) (R c))
    (hbudget : (Fintype.card C : ℝ) * θ < 1) :
    ∃ x : J → X, ∀ c, (fun i : A c => x i.val) ∈ R c := by
  let g : C → (J → X) → ℝ := fun c x => indicator (R c)ᶜ (fun i : A c => x i.val)
  have hmean (c : C) : mean (piWeight μ) (g c) ≤ θ := by
    have he := mean_restrict_injective μ hμ (Subtype.val : A c → J)
      Subtype.val_injective (indicator (R c)ᶜ)
    change mean (piWeight μ) (g c) = _ at he
    rw [he, mean_indicator, mass_compl_eq_one_sub (isProbabilityWeight_pi (fun i : A c => hμ i.val))]
    linarith only [hR c]
  have hall : mean (piWeight μ) (fun x => ∑ c, g c x) < 1 := by
    rw [mean_sum]
    have hle : (∑ c, mean (piWeight μ) (g c)) ≤ (Fintype.card C : ℝ) * θ := by
      calc
        _ ≤ ∑ _c : C, θ := Finset.sum_le_sum fun c _ => hmean c
        _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact hle.trans_lt hbudget
  obtain ⟨x, _hx, hs⟩ := exists_pos_weight_of_mean_lt (isProbabilityWeight_pi hμ) hall
  refine ⟨x, ?_⟩
  intro c
  by_contra hc
  have hentry : g c x = 1 := by
    simp only [g, indicator, Finset.mem_compl, hc, not_false_eq_true, ite_true]
  have hnonneg d : 0 ≤ g d x := by
    dsimp only [g, indicator]
    split_ifs <;> norm_num
  have hle := Finset.single_le_sum (fun d _ => hnonneg d) (Finset.mem_univ c)
  rw [hentry] at hle
  exact (not_lt_of_ge hle) hs

end SingletonTransfer.WeightedKernel
