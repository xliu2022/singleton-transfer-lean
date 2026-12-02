module

public import SingletonTransfer.Palette.DirectedProductLinks
public import SingletonTransfer.Weighted.ConditionalEnergyLowerBound
public import SingletonTransfer.Weighted.InjectionChannelDomination
public import SingletonTransfer.Theorems.HeavySectionFromEnergy

/-! Actual heavy sections in directed products, with constants independent of the number of factors. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Palette

open InjectionChannel WeightedKernel Reduced.Sampling
open scoped BigOperators

universe u
variable {X : Type u} [Fintype X] [DecidableEq X] {t : ℕ}

theorem Independent.directed_product_firstEnergy_lower
    {P : Fin t → Palette 3 X} {U : Finset (Fin t → X)} (hU : (pi P).Independent U)
    (hR : ∀ i, (P i).Rainbow) {r ε : ℝ}
    (hr : 0 < r) (hrsmall : 3*r ≤ 1/4) (hε : 0 ≤ ε)
    (hP : ∀ i, (P i).HasMinCodegree ((1-r)*Fintype.card X))
    (hn : 1 < Fintype.card X) (herr : error (Fin 1) X ≤ ε)
    (hlarge : 1024*(3*r)^2 ≤ mass (piWeight (fun _ : Fin t => uniformWeight X)) U)
    (hsmall : ε ≤ mass (piWeight (fun _ : Fin t => uniformWeight X)) U/16) :
    (mass (piWeight (fun _ : Fin t => uniformWeight X)) U)^2 ≤
      8*(3*r)*firstEnergy (fun _ : Fin t => uniformWeight X) (indicator U) := by
  classical
  let instX : Nonempty X := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt hn)
  let instA : Nonempty (Fin 1 ↪ X) := Function.Embedding.nonempty_of_card_le (by simpa using hn.le)
  let μ := uniformWeight X
  let ν := uniformWeight (Fin 1 ↪ X)
  let s := mass (piWeight (fun _ : Fin t => μ)) U
  let B := anchorEvent (fun _ : Fin 1 => U)
  let β := piWeight (fun _ : Fin t => ν)
  have hμ : IsProbabilityWeight μ := isProbabilityWeight_uniformWeight
  have hν : IsProbabilityWeight ν := isProbabilityWeight_uniformWeight
  have hs : 0 < s := lt_of_lt_of_le (by positivity) hlarge
  have hB := anchorEvent_mass_lower hε (fun _ : Fin t => hn.le)
    (fun j hj _ => by
      have hj0 : j = 0 := by omega
      subst j
      simpa only [error,Fintype.card_fin,Nat.cast_zero,zero_div] using hε)
    (fun _ : Fin 1 => U)
  have hB' : s-ε ≤ mass β B := by
    simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,Nat.cast_one,
      one_mul,pow_one] using hB
  have hhalf : s/2 ≤ mass β B := by linarith only [hB',hsmall,hs]
  have hBpos : 0 < mass β B := (half_pos hs).trans_le hhalf
  have herror : 64*ε^2 ≤ s*mass β B := by
    have hscaled := mul_le_mul_of_nonneg_left hhalf hs.le
    have hsmall' : 16*ε ≤ s := by linarith only [hsmall]
    nlinarith only [hscaled,hsmall',hε,hs,sq_nonneg (s-16*ε)]
  have hstat := stationary (J := Fin 1) (X := X) (by simpa using hn)
  have hpos := kernel_nonneg (J := Fin 1) (X := X) (by simpa using hn)
  have hbound := (meanZeroBound (J := Fin 1) (X := X) (by simpa using hn)).mono
    hμ.1 (error_nonneg (by simpa using hn)) herr
  have hdom := kernel_le_two (J := Fin 1) (X := X)
    (by simpa using hn) (by simp only [Fintype.card_fin]; omega)
  apply TensorDerivative.firstEnergy_lower_of_conditional hμ hν hstat hpos hbound hdom
    (by positivity : 0 < 3*r) hrsmall U B hBpos hlarge herror
  intro a ha
  rw [KGraph.channel_indicator_eq_punctured_mass (fun _ : Fin t => hn)]
  rw [TensorDerivative.conditionalEnergy,
    KGraph.conditional_firstEnergy_eq_punctured (fun _ : Fin t => hn)]
  exact hU.directed_punctured_firstEnergy_lower hR hr (by linarith only [hrsmall]) hP
    (fun _ => hn) a ((mem_anchorEvent _ a).mp ha 0)

theorem Independent.exists_directed_product_heavy_section
    {P : Fin t → Palette 3 X} {U : Finset (Fin t → X)} (hU : (pi P).Independent U)
    (hR : ∀ i, (P i).Rainbow) {r ε : ℝ}
    (hr : 0 < r) (hrsmall : 3*r ≤ 1/4) (hε : 0 ≤ ε)
    (hP : ∀ i, (P i).HasMinCodegree ((1-r)*Fintype.card X))
    (hn : 1 < Fintype.card X) (herr : error (Fin 1) X ≤ ε)
    (hlarge : 1024*(3*r)^2 ≤ mass (piWeight (fun _ : Fin t => uniformWeight X)) U)
    (hsmall : ε ≤ mass (piWeight (fun _ : Fin t => uniformWeight X)) U/16) :
    ∃ (i : Fin t) (a : X),
      (1/64 : ℝ)*(mass (piWeight (fun _ : Fin t => uniformWeight X)) U/(3*r))^
        (3/2 : ℝ) ≤ coordinateMean (fun _ : Fin t => uniformWeight X) (indicator U) i a := by
  let instX : Nonempty X := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt hn)
  exact exists_heavy_section_of_firstEnergy (fun _ => isProbabilityWeight_uniformWeight)
    (by positivity : 0 < 3*r) U hlarge
    (hU.directed_product_firstEnergy_lower hR hr hrsmall hε hP hn herr hlarge hsmall)

end SingletonTransfer.Palette
