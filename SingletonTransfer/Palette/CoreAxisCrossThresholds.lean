module

public import SingletonTransfer.Palette.CoreAxisCrossEdge

/-! # Uniform lower section bounds suffice for actual core-axis completion -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.CoreAxis

open Finset WeightedKernel Reduced.Sampling InjectionChannel
open scoped BigOperators

universe u v w z

variable {I : Type u} [Fintype I] [DecidableEq I] [Nonempty I] [Nontrivial I]
  {B : I → Type v} {A : I → Type w}
  [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
  [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
  {m : ℕ} {C : ∀ i, ProperFace (m + 2) (A i) → Type z}
  [∀ i J, Nonempty (C i J)]
  {κ : Type*} {V : κ → Type*} {R : Type*} [DecidableEq R]
  {P : ∀ i, CoreFacePalette (m + 1) (B i) (A i) (C i)}
  {F : ∀ a, KGraph (m + 2) (V a)} {χ : TypeSpace B A → Option R}

theorem Admissible.root_sections_forbid_of_bounds (hχ : Admissible P F χ)
    {r ε a b c : ℝ} (hr : 0 < r) (hr3 : r ≤ 1 / 3) (hε : 0 ≤ ε)
    (hP : ∀ i, (P i).aux.support.HasMinCodegree ((1 - r) * Fintype.card (A i)))
    (hm : ∀ i, m < Fintype.card (A i))
    (herr : ∀ d ≤ m, ∀ i, error (Fin d) (A i) ≤ ε)
    (ha : 0 ≤ a) (hb : 0 < b) (hc : 0 < c)
    (hcross : 36 * r ^ 2 < b * c)
    (hbudget : (m : ℝ) * ε + 4 * ε ^ 2 / b + 4 * ε ^ 2 / c < a ^ m)
    (j : I) (l : R) (t : Fin (m + 2) → B j ⊕ A j)
    (hfirst : b ≤ rootMass χ j l (t 0)) (hsecond : c ≤ rootMass χ j l (t 1))
    (hrest : ∀ d : Fin m, a ≤ rootMass χ j l (t d.succ.succ))
    (p₀ : FacePalette.Profile (C j)) :
    KGraph.tupleEdge t ∉ ((P j).profileGraph p₀).edges := by
  apply hχ.root_sections_forbid_tuple hr hr3 hε hP hm herr j l t
    (hb.trans_le hfirst) (hc.trans_le hsecond) ?_ ?_ p₀
  · exact hcross.trans_le (mul_le_mul hfirst hsecond hc.le (hb.le.trans hfirst))
  · have hprod : a ^ m ≤ ∏ d : Fin m, rootMass χ j l (t d.succ.succ) := by
      calc
        _ = ∏ _d : Fin m, a := by simp only [prod_const, card_univ, Fintype.card_fin]
        _ ≤ _ := prod_le_prod₀ (fun _ _ => ha) (fun d _ => hrest d)
    have hleft := div_le_div_of_nonneg_left (show 0 ≤ 4 * ε ^ 2 by positivity) hb hfirst
    have hright := div_le_div_of_nonneg_left (show 0 ≤ 4 * ε ^ 2 by positivity) hc hsecond
    linarith only [hbudget, hprod, hleft, hright]

end SingletonTransfer.CoreAxis
