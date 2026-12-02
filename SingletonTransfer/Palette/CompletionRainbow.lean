module

public import SingletonTransfer.Palette.CompletionSampling
public import SingletonTransfer.Weighted.EmpiricalSampling

/-! Removing repeated tuple positions costs at most two completions. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Palette

open TestSystem Finset WeightedKernel

universe u
attribute [local instance] Classical.propDecidable
variable {V : Type u} [Fintype V]

theorem completionSet_card_le_rainbowPart_add_two (P : Palette 3 V) (f : Fin 3)
    (x : OtherPositions f → V) (hx : Function.Injective x) :
    (P.completionSet f x).card ≤ (P.rainbowPart.completionSet f x).card+2 := by
  classical
  let S := univ.image x
  have hS : S.card ≤ 2 := by
    have h := card_image_le (f := x) (s := univ)
    have hc : Fintype.card (OtherPositions f) = 2 := by
      simpa only [Fintype.card_fin] using (Fintype.card_congr (finSuccAboveEquiv f)).symm
    simpa only [card_univ,hc] using h
  have hsub : P.completionSet f x ⊆ P.rainbowPart.completionSet f x ∪ S := by
    intro v hv
    by_cases hs : v ∈ S
    · exact mem_union.mpr (Or.inr hs)
    · apply mem_union.mpr
      apply Or.inl
      apply (mem_completionSet _ _ _ _).mpr
      apply mem_rainbowPart.mpr
      refine ⟨(mem_completionSet _ _ _ _).mp hv,completeTuple_injective f hx ?_⟩
      intro i hi
      exact hs (Finset.mem_image.mpr ⟨i,mem_univ _,hi.symm⟩)
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left hS _))

omit [Fintype V] in
theorem CompletionDegreeAtLeast.rainbowPart_hasMinCodegree {n : ℕ}
    {P : Palette 3 (Fin n)} {d : ℝ} (hP : P.CompletionDegreeAtLeast (uniformFinWeight n) d)
    (hn : 0 < n) : P.rainbowPart.HasMinCodegree (d*n-2) := by
  intro f x hx
  have h := hP f x
  have hm : mass (uniformFinWeight n) (P.completionSet f x) =
      ((P.completionSet f x).card : ℝ)/n := by
    simp only [mass,uniformFinWeight,sum_const,nsmul_eq_mul,mul_one_div]
  rw [hm] at h
  have hd := (le_div_iff₀ (Nat.cast_pos.mpr hn)).mp h
  have hc : ((P.completionSet f x).card : ℝ) ≤
      ((P.rainbowPart.completionSet f x).card : ℝ)+2 := by
    exact_mod_cast completionSet_card_le_rainbowPart_add_two P f x hx
  linarith only [hd,hc]

end SingletonTransfer.Palette
