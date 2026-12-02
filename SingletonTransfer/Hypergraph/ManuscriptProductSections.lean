module

public import SingletonTransfer.Hypergraph.ExactAnchoredCrossEdge
public import SingletonTransfer.Hypergraph.ExactProductIndependentMass
public import SingletonTransfer.Hypergraph.ExactProductHeavySection
public import SingletonTransfer.Hypergraph.AnchoredCrossEdge

/-! # Manuscript Lemmas 4.11--4.13 with the exact injection error

The only hypotheses are the original minimum codegrees and the displayed
numerical inequalities. No channel estimates, anchor events, conditional
spectral bounds, or section-existence assertions are supplied by callers.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.KGraph

open InjectionChannel WeightedKernel Reduced.Sampling
open scoped BigOperators

universe u v

variable {I : Type u} [Fintype I] [DecidableEq I] [Nonempty I]
  {X : Type v} [Fintype X] [DecidableEq X] {m : ℕ}

theorem exists_anchored_cross_edge_manuscript
    (G : I → KGraph (m + 2) X) (hmpos : 1 ≤ m) (hm : m < Fintype.card X)
    {r : ℝ} (hr : 0 < r) (hr12 : r < 1 / 12)
    (hG : ∀ i, (G i).HasMinCodegree ((1 - r) * Fintype.card X))
    (A : Fin m → Finset (I → X)) (B C : Finset (I → X))
    (hb : 0 < mass (piWeight (fun _ : I => uniformWeight X)) B)
    (hc : 0 < mass (piWeight (fun _ : I => uniformWeight X)) C)
    (hcross : 36 * r ^ 2 < mass (piWeight (fun _ : I => uniformWeight X)) B *
      mass (piWeight (fun _ : I => uniformWeight X)) C)
    (hbudget : ((m : ℝ) - 1) * exactError m (Fintype.card X) +
      4 * exactError m (Fintype.card X) ^ 2 *
        (1 / mass (piWeight (fun _ : I => uniformWeight X)) B +
          1 / mass (piWeight (fun _ : I => uniformWeight X)) C) <
      ∏ j, mass (piWeight (fun _ : I => uniformWeight X)) (A j)) :
    ∃ t : Fin (m + 2) → I → X, tupleEdge t ∈ (pi G).edges ∧
      t 0 ∈ B ∧ t 1 ∈ C ∧ ∀ j : Fin m, t j.succ.succ ∈ A j := by
  have herr : ∀ j ≤ m, ∀ _ : I, exactError j (Fintype.card X) ≤
      exactError m (Fintype.card X) := fun _ hj _ => exactError_mono hj hm
  have hbudget' : ((m - 1 : ℕ) : ℝ) * exactError m (Fintype.card X) +
      4 * exactError m (Fintype.card X) ^ 2 /
        mass (piWeight (fun _ : I => uniformWeight X)) B +
      4 * exactError m (Fintype.card X) ^ 2 /
        mass (piWeight (fun _ : I => uniformWeight X)) C <
      ∏ j, mass (piWeight (fun _ : I => uniformWeight X)) (A j) := by
    rw [Nat.cast_sub hmpos, Nat.cast_one]
    convert hbudget using 1; ring
  obtain ⟨a, ha, x, y, hx, hy, hxy⟩ := exists_anchored_cross_edge_exact G hr
    (by linarith only [hr12]) (exactError_nonneg _ _) hG (fun _ => hm) herr
    A B C hb hc hcross hbudget'
  exact anchored_tuple_of_cross_edge G A B C a ha x y hx hy hxy

theorem Independent.product_mass_le_manuscript
    {G : I → KGraph (m + 2) X} {U : Finset (I → X)} (hU : (pi G).Independent U)
    (hmpos : 1 ≤ m) (hm : m < Fintype.card X)
    {r : ℝ} (hr : 0 < r) (hr12 : r < 1 / 12)
    (hG : ∀ i, (G i).HasMinCodegree ((1 - r) * Fintype.card X))
    (hsmall : exactError m (Fintype.card X) ≤ r ^ m / (2 * (m : ℝ))) :
    mass (piWeight (fun _ : I => uniformWeight X)) U ≤
      r + Real.sqrt 2 * exactError m (Fintype.card X) * r ^ ((1 - (m : ℝ)) / 2) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hbudget : (m : ℝ) * exactError m (Fintype.card X) ≤ r ^ m / 2 := by
    have hh := (le_div_iff₀ (show 0 < 2 * (m : ℝ) by positivity)).mp hsmall
    nlinarith only [hh]
  exact hU.product_mass_le_exact hmpos hr (by linarith only [hr12])
    (exactError_nonneg _ _) hG (fun _ => hm)
    (fun _ hj _ => exactError_mono hj hm) hbudget

omit [Fintype I] [DecidableEq I] [Nonempty I] in
theorem Independent.exists_product_heavy_section_manuscript {t : ℕ} [Nonempty (Fin t)]
    {G : Fin t → KGraph (m + 2) X} {U : Finset (Fin t → X)}
    (hU : (pi G).Independent U) (hmpos : 1 ≤ m)
    {r : ℝ} (hr : 0 < r) (hr12 : r < 1 / 12)
    (hG : ∀ i, (G i).HasMinCodegree ((1 - r) * Fintype.card X))
    (horder : 2 * m ≤ Fintype.card X)
    (hlarge : 1024 * (3 * r) ^ 2 ≤ mass (piWeight (fun _ : Fin t => uniformWeight X)) U)
    (hsmall₁ : exactError m (Fintype.card X) ≤
      mass (piWeight (fun _ : Fin t => uniformWeight X)) U ^ m / (2 * (m : ℝ)))
    (hsmall₂ : exactError m (Fintype.card X) ^ 2 ≤
      mass (piWeight (fun _ : Fin t => uniformWeight X)) U ^ (m + 1) / 128) :
    ∃ (i : Fin t) (a : X),
      (1 / 64 : ℝ) * (mass (piWeight (fun _ : Fin t => uniformWeight X)) U / (3 * r)) ^
        (3 / 2 : ℝ) ≤ coordinateMean (fun _ : Fin t => uniformWeight X) (indicator U) i a := by
  have hm : m < Fintype.card X := by omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hbudget : (m : ℝ) * exactError m (Fintype.card X) ≤
      mass (piWeight (fun _ : Fin t => uniformWeight X)) U ^ m / 2 := by
    have hh := (le_div_iff₀ (show 0 < 2 * (m : ℝ) by positivity)).mp hsmall₁
    nlinarith only [hh]
  exact hU.exists_product_heavy_section_exact hr (by linarith only [hr12])
    (exactError_nonneg _ _) hG hm horder (fun _ hj => exactError_mono hj hm)
    hlarge hbudget (by linarith only [hsmall₂])

end SingletonTransfer.KGraph
