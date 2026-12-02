module

public import SingletonTransfer.Palette.DirectedProductHeavySection
public import SingletonTransfer.Weighted.PinnedSliceDeletion

/-! Distinct heavy pins in an actual independent set of an ordered product. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Palette

open WeightedKernel Reduced.Sampling InjectionChannel

universe u
variable {X : Type u} [Fintype X] [DecidableEq X] {t : ℕ}

theorem Independent.exists_many_directed_heavy_pins
    {P : Fin t → Palette 3 X} {U : Finset (Fin t → X)}
    (hU : (pi P).Independent U) (hR : ∀ i, (P i).Rainbow) {r ε s₀ τ : ℝ}
    (hr : 0 < r) (hrsmall : 3*r ≤ 1/4) (hε : 0 ≤ ε) (hτ : 0 < τ)
    (hP : ∀ i, (P i).HasMinCodegree ((1-r)*Fintype.card X))
    (hn : 1 < Fintype.card X) (herr : error (Fin 1) X ≤ ε)
    (hlarge : 1024*(3*r)^2 ≤ s₀) (hsmall : ε ≤ s₀/16)
    (hthreshold : τ ≤ (1/64 : ℝ)*(s₀/(3*r))^(3/2 : ℝ))
    (hdelete : s₀+3/(Fintype.card X : ℝ) ≤
      mass (piWeight (fun _ : Fin t => uniformWeight X)) U) :
    ∃ pins : Fin 3 ↪ Fin t × X, ∀ j,
      τ ≤ coordinateMean (fun _ : Fin t => uniformWeight X)
        (indicator U) (pins j).1 (pins j).2 := by
  let instX : Nonempty X := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt hn)
  have hs₀ : 0 < s₀ := (show 0 < 1024*(3*r)^2 by positivity).trans_le hlarge
  apply exists_heavy_pins_of_remainders U 3 hτ
  intro B hB
  have hcard : (B.card : ℝ)/(Fintype.card X : ℝ) ≤ 3/(Fintype.card X : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hB.le) (Nat.cast_nonneg _)
  have hlower : s₀ ≤ mass (piWeight (fun _ : Fin t => uniformWeight X)) (deletePins U B) := by
    have hl := mass_deletePins_lower U B
    linarith only [hl,hcard,hdelete]
  have hrem : (pi P).Independent (deletePins U B) := by
    intro z hz hsub
    exact hU z hz (fun j => Finset.sdiff_subset (hsub j))
  obtain ⟨i,a,hia⟩ := hrem.exists_directed_product_heavy_section hR hr hrsmall hε hP hn herr
    (hlarge.trans hlower) (hsmall.trans (div_le_div_of_nonneg_right hlower (by norm_num)))
  refine ⟨(i,a),hthreshold.trans (LE.le.trans ?_ hia)⟩
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact Real.rpow_le_rpow (div_nonneg hs₀.le (by positivity))
    (div_le_div_of_nonneg_right hlower (by positivity)) (by norm_num)

end SingletonTransfer.Palette
