module

public import SingletonTransfer.Weighted.RootPartitionFibers

/-! Integrating a pointwise section bound outside an actual coordinate closure. -/

@[expose] public section

namespace SingletonTransfer.WeightedKernel

universe u v
variable {I : Type u} [Fintype I] [DecidableEq I]
  {X : I → Type v} [∀ i, Fintype (X i)]

theorem mass_le_coordinate_closure {μ : ∀ i, X i → ℝ}
    (hμ : ∀ i, Palette.IsProbabilityWeight (μ i))
    (F : Finset (∀ i, X i)) (i : I) (D : Finset (X i)) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (hout : ∀ a, a ∉ D → coordinateMean μ (indicator F) i a ≤ ξ) :
    mass (piWeight μ) F ≤ mass (μ i) D+ξ := by
  classical
  have hp (a : X i) : coordinateMean μ (indicator F) i a ≤ indicator D a+ξ := by
    by_cases ha : a ∈ D
    · have hh := coordinateMean_le hμ
        (fun x => by unfold indicator; split_ifs <;> norm_num : ∀ x, indicator F x ≤ 1) i a
      simp only [indicator,ite_eq_left ha]
      linarith only [hh,hξ]
    · simpa only [indicator,ite_eq_right ha,zero_add] using hout a ha
  have hh := mean_mono (hμ i).1 hp
  rw [mean_coordinateMean hμ,mean_indicator,mean_add,mean_indicator,mean_const (hμ i)] at hh
  exact hh

end SingletonTransfer.WeightedKernel
