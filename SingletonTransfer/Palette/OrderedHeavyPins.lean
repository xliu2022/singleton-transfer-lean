module

public import SingletonTransfer.Palette.PinnedOrderedProduct
public import SingletonTransfer.Weighted.PinnedAnchorSelection

/-!
# Actual heavy pins of an ordered product independent set lie in one coordinate

The two reserved positions are chosen in different coordinates. Each side
then loses at most one original codegree deficit, and the remaining
coordinates are coupled by their actual punctured link kernels.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Palette

open Finset PrescribedInjection PinnedProduct WeightedKernel Reduced.Sampling

universe u v

variable {k : ℕ} {I : Type u} {X : Type v}
  [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]

theorem Independent.ordered_heavy_pins_coordinate_eq {G : I → Palette k X}
    {U : Finset (I → X)} (hU : (Palette.pi G).Independent U) {r τ : ℝ}
    (hR : ∀ i, (G i).Rainbow)
    (hG : ∀ i, (G i).HasMinCodegree ((1 - r) * Fintype.card X))
    (hr : 0 < r) (hr3 : r ≤ 1 / 3) (hτ : 0 < τ) (hrt : r < τ / 8)
    (hn : 0 < Fintype.card X) (hnk : 4 * k ≤ Fintype.card X)
    (pins : Fin k ↪ I × X)
    (hheavy : ∀ j, τ ≤ coordinateMean (fun _ : I => uniformWeight X)
      (indicator U) (pins j).1 (pins j).2)
    (herr : 2 * (k : ℝ) / Fintype.card X ≤ τ / 4)
    (hbudget : 2 * (2 * (k : ℝ) / Fintype.card X) ^ 2 / (τ / 4) ^ 2 <
      (τ - 2 * (k : ℝ) / Fintype.card X) ^ (k - 2) -
        ((k - 2 : ℕ) : ℝ) * (2 * (k : ℝ) / Fintype.card X)) (p q : Fin k) :
    (pins p).1 = (pins q).1 := by
  by_contra hcoord
  have hpq : p ≠ q := fun he => hcoord (congrArg (fun j => (pins j).1) he)
  have hrest : (twoRest p q).card = k - 2 := by
    have hc := card_twoRest_add_two hpq
    rw [Fintype.card_fin] at hc
    omega
  have horder : k ≤ Fintype.card X := by omega
  obtain ⟨b, hb, hbp, hbq⟩ := exists_anchor_with_large_sections pins hn hnk
    (twoRest p q) p q (left_not_mem_twoRest p q) (right_not_mem_twoRest p q)
    (fun _ => U) hτ hheavy herr (by simpa only [hrest] using hbudget)
  obtain ⟨μ, ν, hμ, hν, hcoupling, hlp, hlq⟩ :=
    exists_ordered_completion_laws G hR hG hr hr3 horder pins p q hcoord b
  have hf (x : I → X) : indicator U x ∈ Set.Icc (0 : ℝ) 1 := by
    unfold indicator
    split_ifs <;> constructor <;> norm_num
  have hmp : τ / 2 - r ≤ mean μ (indicator U) := by
    have hh := hlp (indicator U) hf
    linarith only [hbp, hh]
  have hmq : τ / 2 - r ≤ mean ν (indicator U) := by
    have hh := hlq (indicator U) hf
    linarith only [hbq, hh]
  have hcross := hcoupling.cross_mean_le_sq hμ hν (indicator U) (indicator U)
    (fun x => (hf x).1) (fun x => (hf x).2) (fun x => (hf x).1) (fun x => (hf x).2)
    (by
      intro x y hx hy
      have hxU : x ∈ U := by
        by_contra h
        exact hx (ite_eq_right h)
      have hyU : y ∈ U := by
        by_contra h
        exact hy (ite_eq_right h)
      exact independent_ordered_completion_cross hU pins p q hpq b hb x y hxU hyU)
  have hpos : 0 < τ / 2 - r := by linarith only [hτ, hrt]
  have hprod := mul_le_mul hmp hmq hpos.le (hpos.le.trans hmp)
  nlinarith only [hprod, hcross, hrt, hr]

theorem Independent.ordered_heavy_pins_one_coordinate {G : I → Palette k X}
    {U : Finset (I → X)} (hU : (Palette.pi G).Independent U) {r τ : ℝ}
    (hk : 0 < k) (hR : ∀ i, (G i).Rainbow)
    (hG : ∀ i, (G i).HasMinCodegree ((1 - r) * Fintype.card X))
    (hr : 0 < r) (hr3 : r ≤ 1 / 3) (hτ : 0 < τ) (hrt : r < τ / 8)
    (hn : 0 < Fintype.card X) (hnk : 4 * k ≤ Fintype.card X)
    (pins : Fin k ↪ I × X)
    (hheavy : ∀ j, τ ≤ coordinateMean (fun _ : I => uniformWeight X)
      (indicator U) (pins j).1 (pins j).2)
    (herr : 2 * (k : ℝ) / Fintype.card X ≤ τ / 4)
    (hbudget : 2 * (2 * (k : ℝ) / Fintype.card X) ^ 2 / (τ / 4) ^ 2 <
      (τ - 2 * (k : ℝ) / Fintype.card X) ^ (k - 2) -
        ((k - 2 : ℕ) : ℝ) * (2 * (k : ℝ) / Fintype.card X)) :
    ∃ i : I, ∀ p, (pins p).1 = i :=
  ⟨(pins ⟨0, hk⟩).1, fun p => hU.ordered_heavy_pins_coordinate_eq hR hG hr hr3 hτ hrt hn hnk
    pins hheavy herr hbudget p ⟨0, hk⟩⟩

end SingletonTransfer.Palette
