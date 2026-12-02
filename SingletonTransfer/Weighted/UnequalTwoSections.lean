module

public import SingletonTransfer.Weighted.TwoLargeSections

/-! A two-section deviation estimate with distinct, actual section means. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.WeightedChannel

open WeightedKernel

universe u v
variable {X : Type u} {Y : Type v} [Fintype X] [Fintype Y]

theorem MeanZeroBound.two_sections {μ : X → ℝ} {ν : Y → ℝ}
    {K : Y → X → ℝ} {ε ρ : ℝ} (hK : MeanZeroBound μ ν K ε)
    (hμ : Palette.IsProbabilityWeight μ) (hν : ∀ y, 0 ≤ ν y)
    (hstat : Stationary μ ν K)
    (f g : X → ℝ) (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1)
    (hf : 0 < mean μ f) (hg : 0 < mean μ g)
    (hcross : 4*ρ^2 < mean μ f*mean μ g) (C : Finset Y)
    (hC : ∀ y ∈ C, apply μ K f y*apply μ K g y ≤ ρ^2) :
    mass ν C ≤ 4*ε^2/mean μ f+4*ε^2/mean μ g := by
  classical
  let A := Finset.univ.filter (fun y => apply μ K f y < mean μ f/2)
  let B := Finset.univ.filter (fun y => apply μ K g y < mean μ g/2)
  have hA := hK.lower_tail_mass_le hμ hν hstat f hf0 hf1 hf
  have hB := hK.lower_tail_mass_le hμ hν hstat g hg0 hg1 hg
  have hsub : C ⊆ A ∪ B := by
    intro y hy
    by_contra hn
    have hyf : mean μ f/2 ≤ apply μ K f y := by
      by_contra h
      exact hn (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt_of_not_ge h⟩))
    have hyg : mean μ g/2 ≤ apply μ K g y := by
      by_contra h
      exact hn (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt_of_not_ge h⟩))
    have hprod := mul_le_mul hyf hyg (half_pos hg).le ((half_pos hf).le.trans hyf)
    nlinarith only [hprod,hC y hy,hcross]
  exact (mass_mono hν hsub).trans ((mass_union_le hν A B).trans (add_le_add hA hB))

end SingletonTransfer.WeightedChannel
