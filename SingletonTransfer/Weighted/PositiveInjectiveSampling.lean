module

public import SingletonTransfer.Weighted.IndependentMarginals

/-! A positive constrained mass above the collision budget gives a supported injection. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.WeightedKernel

open Finset
open scoped BigOperators

universe u v

theorem exists_supported_injective_of_mass_gt
    {J : Type u} {V : Type v} [Fintype J] [DecidableEq J] [Fintype V]
    (μ : J → V → ℝ) (hμ : ∀ j, Palette.IsProbabilityWeight (μ j))
    {B : ℝ} (hB : 0 ≤ B) (hmax : ∀ j v, μ j v ≤ B)
    (G : Finset (J → V))
    (hG : (Fintype.card J : ℝ)^2 * B < mass (piWeight μ) G) :
    ∃ f ∈ G, Function.Injective f ∧ ∀ j, 0 < μ j (f j) := by
  classical
  have hprob := isProbabilityWeight_pi hμ
  have hcollision := mean_noninjective_unequal_le μ hμ hB hmax
  let g : (J → V) → ℝ := fun f =>
    (if Function.Injective f then 0 else 1) - indicator G f
  have hg : mean (piWeight μ) g < 0 := by
    dsimp [g]
    rw [mean_sub, mean_indicator]
    linarith
  obtain ⟨f,hfpos,hf⟩ := exists_pos_weight_of_mean_lt hprob hg
  have hfG : f ∈ G := by
    by_contra hn
    simp only [g, indicator, hn, ite_false, sub_zero] at hf
    split_ifs at hf <;> norm_num at hf
  have hfinj : Function.Injective f := by
    by_contra hn
    simp [g, indicator, hfG, hn] at hf
  refine ⟨f,hfG,hfinj,?_⟩
  intro j
  have hn : μ j (f j) ≠ 0 := by
    intro hz
    have he : piWeight μ f = 0 := Finset.prod_eq_zero (mem_univ j) hz
    rw [he] at hfpos
    exact lt_irrefl _ hfpos
  exact lt_of_le_of_ne ((hμ j).1 (f j)) (Ne.symm hn)

end SingletonTransfer.WeightedKernel
