module

public import SingletonTransfer.Weighted.ChannelDeviation
public import SingletonTransfer.Weighted.SetSections

/-! Two large conditional means leave only a small event on which their product is suppressed. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.WeightedChannel

open WeightedKernel

universe u v
variable {X : Type u} {Y : Type v} [Fintype X] [Fintype Y]

theorem MeanZeroBound.two_large_sections {μ : X → ℝ} {ν : Y → ℝ}
    {K : Y → X → ℝ} {ε ρ u : ℝ} (hK : MeanZeroBound μ ν K ε)
    (hμ : Palette.IsProbabilityWeight μ) (hν : ∀ y, 0 ≤ ν y)
    (hstat : Stationary μ ν K) (hρ : 0 ≤ ρ) (hu : 2*ρ < u)
    (f g : X → ℝ) (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1)
    (hf : u ≤ mean μ f) (hg : u ≤ mean μ g) (C : Finset Y)
    (hC : ∀ y ∈ C, apply μ K f y*apply μ K g y ≤ ρ^2) :
    mass ν C ≤ 8*ε^2/u := by
  classical
  have hu0 : 0 < u := lt_of_le_of_lt (by positivity) hu
  let A := Finset.univ.filter (fun y => apply μ K f y < mean μ f/2)
  let B := Finset.univ.filter (fun y => apply μ K g y < mean μ g/2)
  have hA := hK.lower_tail_mass_le hμ hν hstat f hf0 hf1 (hu0.trans_le hf)
  have hB := hK.lower_tail_mass_le hμ hν hstat g hg0 hg1 (hu0.trans_le hg)
  have hsub : C ⊆ A ∪ B := by
    intro y hy
    by_contra hn
    have hnf : mean μ f/2 ≤ apply μ K f y := by
      by_contra h
      exact hn (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt_of_not_ge h⟩))
    have hng : mean μ g/2 ≤ apply μ K g y := by
      by_contra h
      exact hn (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt_of_not_ge h⟩))
    have hyf : u/2 ≤ apply μ K f y := (div_le_div_of_nonneg_right hf (by norm_num)).trans hnf
    have hyg : u/2 ≤ apply μ K g y := (div_le_div_of_nonneg_right hg (by norm_num)).trans hng
    have hprod := mul_le_mul hyf hyg (half_pos hu0).le ((half_pos hu0).le.trans hyf)
    nlinarith only [hprod,hC y hy,hu,hρ,sq_nonneg (u-2*ρ)]
  have hAf : 4*ε^2/mean μ f ≤ 4*ε^2/u :=
    div_le_div_of_nonneg_left (by positivity) hu0 hf
  have hBg : 4*ε^2/mean μ g ≤ 4*ε^2/u :=
    div_le_div_of_nonneg_left (by positivity) hu0 hg
  calc
    mass ν C ≤ mass ν (A ∪ B) := mass_mono hν hsub
    _ ≤ mass ν A+mass ν B := mass_union_le hν A B
    _ ≤ 4*ε^2/mean μ f+4*ε^2/mean μ g := add_le_add hA hB
    _ ≤ 4*ε^2/u+4*ε^2/u := add_le_add hAf hBg
    _ = 8*ε^2/u := by ring

end SingletonTransfer.WeightedChannel
