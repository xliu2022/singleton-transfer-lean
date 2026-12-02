module

public import SingletonTransfer.Hypergraph.ProductLinkEnergy
public import SingletonTransfer.Weighted.ConditionalEnergyLowerBound
public import SingletonTransfer.Weighted.InjectionChannelDomination
public import SingletonTransfer.Weighted.ExactInjectionJointMoments
public import SingletonTransfer.Theorems.HeavySectionFromEnergy

/-!
# Actual global heavy sections in dense hypergraph products

The source assumptions concern only original minimum coface degrees and
explicit scalar sampling bounds. The conditional spectral estimates, the
event probability, and all first-level error bounds are proved from actual
finite injections. The number of factors does not enter the constants.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.KGraph

open InjectionChannel WeightedKernel Reduced.Sampling
open scoped BigOperators

universe u

variable {X : Type u} [Fintype X] [DecidableEq X] {m t : ℕ} [Nonempty (Fin t)]

theorem Independent.product_firstEnergy_lower_exact
    {G : Fin t → KGraph (m + 2) X} {U : Finset (Fin t → X)}
    (hU : (pi G).Independent U) {r ε : ℝ}
    (hr : 0 < r) (hrsmall : 3 * r ≤ 1 / 4) (hε : 0 ≤ ε)
    (hG : ∀ i, (G i).HasMinCodegree ((1 - r) * Fintype.card X))
    (hm : m < Fintype.card X) (horder : 2 * m ≤ Fintype.card X)
    (herr : ∀ j ≤ m, exactError j (Fintype.card X) ≤ ε)
    (hlarge : 1024 * (3 * r) ^ 2 ≤ mass (piWeight (fun _ : Fin t => uniformWeight X)) U)
    (hsmall₁ : (m : ℝ) * ε ≤ (mass (piWeight (fun _ : Fin t => uniformWeight X)) U) ^ m / 2)
    (hsmall₂ : 128 * ε ^ 2 ≤ (mass (piWeight (fun _ : Fin t => uniformWeight X)) U) ^ (m + 1)) :
    (mass (piWeight (fun _ : Fin t => uniformWeight X)) U) ^ 2 ≤
      8 * (3 * r) * firstEnergy (fun _ : Fin t => uniformWeight X) (indicator U) := by
  classical
  let instX : Nonempty X := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt hm)
  let instA : Nonempty (Fin m ↪ X) := Function.Embedding.nonempty_of_card_le (by simpa using hm.le)
  let μ := uniformWeight X
  let ν := uniformWeight (Fin m ↪ X)
  let s := mass (piWeight (fun _ : Fin t => μ)) U
  let B := anchorEvent (fun _ : Fin m => U)
  let β := piWeight (fun _ : Fin t => ν)
  have hμ : Palette.IsProbabilityWeight μ := isProbabilityWeight_uniformWeight
  have hν : Palette.IsProbabilityWeight ν := isProbabilityWeight_uniformWeight
  have hs : 0 < s := lt_of_lt_of_le (by positivity) hlarge
  have hB := anchorEvent_mass_lower_exact hε (fun _ : Fin t => hm.le)
    (fun j hj _ => herr j hj.le) (fun _ : Fin m => U)
  have hB' : s ^ m - (m : ℝ) * ε ≤ mass β B := by
    have hb : s ^ m - ((m - 1 : ℕ) : ℝ) * ε ≤ mass β B := by
      simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hB
    have hc := mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.sub_le m 1) : ((m - 1 : ℕ) : ℝ) ≤ m) hε
    linarith only [hb, hc]
  have hP : s ^ m / 2 ≤ mass β B := by linarith
  have hPpos : 0 < mass β B := (div_pos (pow_pos hs m) (by norm_num)).trans_le hP
  have hPscaled := mul_le_mul_of_nonneg_left hP hs.le
  have herror : 64 * ε ^ 2 ≤ s * mass β B := by
    change 128 * ε ^ 2 ≤ s ^ (m + 1) at hsmall₂
    rw [pow_succ s m] at hsmall₂
    nlinarith only [hPscaled, hsmall₂]
  have hstat := stationary (J := Fin m) (X := X) (by simpa using hm)
  have hpos := kernel_nonneg (J := Fin m) (X := X) (by simpa using hm)
  have hbound := (exact_meanZeroBound hm).mono
    hμ.1 (exactError_nonneg _ _) (herr m le_rfl)
  have hdom := kernel_le_two (J := Fin m) (X := X)
    (by simpa using hm) (by simpa using horder)
  apply TensorDerivative.firstEnergy_lower_of_conditional hμ hν hstat hpos hbound hdom
    (by positivity : 0 < 3 * r) hrsmall U B hPpos hlarge herror
  intro a ha
  rw [channel_indicator_eq_punctured_mass (fun _ : Fin t => hm)]
  rw [TensorDerivative.conditionalEnergy, conditional_firstEnergy_eq_punctured (fun _ : Fin t => hm)]
  exact hU.punctured_firstEnergy_lower hr (by linarith) hG (fun _ => hm) a
    ((mem_anchorEvent _ a).1 ha)

theorem Independent.exists_product_heavy_section_exact
    {G : Fin t → KGraph (m + 2) X} {U : Finset (Fin t → X)}
    (hU : (pi G).Independent U) {r ε : ℝ}
    (hr : 0 < r) (hrsmall : 3 * r ≤ 1 / 4) (hε : 0 ≤ ε)
    (hG : ∀ i, (G i).HasMinCodegree ((1 - r) * Fintype.card X))
    (hm : m < Fintype.card X) (horder : 2 * m ≤ Fintype.card X)
    (herr : ∀ j ≤ m, exactError j (Fintype.card X) ≤ ε)
    (hlarge : 1024 * (3 * r) ^ 2 ≤ mass (piWeight (fun _ : Fin t => uniformWeight X)) U)
    (hsmall₁ : (m : ℝ) * ε ≤ (mass (piWeight (fun _ : Fin t => uniformWeight X)) U) ^ m / 2)
    (hsmall₂ : 128 * ε ^ 2 ≤ (mass (piWeight (fun _ : Fin t => uniformWeight X)) U) ^ (m + 1)) :
    ∃ (i : Fin t) (a : X),
      (1 / 64 : ℝ) * (mass (piWeight (fun _ : Fin t => uniformWeight X)) U / (3 * r)) ^
        (3 / 2 : ℝ) ≤ coordinateMean (fun _ : Fin t => uniformWeight X) (indicator U) i a := by
  let instX : Nonempty X := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt hm)
  exact exists_heavy_section_of_firstEnergy (fun _ => isProbabilityWeight_uniformWeight)
    (by positivity : 0 < 3 * r) U hlarge
    (hU.product_firstEnergy_lower_exact hr hrsmall hε hG hm horder herr hlarge hsmall₁ hsmall₂)

end SingletonTransfer.KGraph
