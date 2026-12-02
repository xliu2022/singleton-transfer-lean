module

public import SingletonTransfer.Hypergraph.ProductRootConcentration
public import SingletonTransfer.Palette.GeneralFaceSelectorScalars

/-! # Manuscript Lemma 4.16 with the stated root parameters

Here `r = 2/(2q+1)`, `ξ = r^3`, `T = 2^20 h^2`, and
`η = (h-1)/T`. The manuscript threshold determines every scalar premise;
the common order is chosen before the number of factors and their graphs.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.KGraph

open WeightedKernel Reduced.Sampling Palette

def manuscriptRootEta (h : ℕ) : ℝ := ((h : ℝ) - 1) / shadowSelectorLength h

universe u

theorem exists_manuscript_root_concentration_order (m q h : ℕ)
    (hkh : m + 3 ≤ h) (hq : generalFaceSelectorBound (m + 3) h ≤ q) :
    ∃ N : ℕ, 0 < N ∧
      ∀ (X : Type u) [Fintype X] [DecidableEq X] (t : ℕ) [Nonempty (Fin t)],
      N ≤ Fintype.card X → ∀ (G : Fin t → KGraph (m + 3) X)
      (χ : (Fin t → X) → Option (Fin q)),
      (∀ i, (G i).HasMinCodegree ((1 - directedGuardDeficit q) * Fintype.card X)) →
      (∀ l, (pi G).Independent (RootPartition.fiber χ l)) →
      mass (piWeight (fun _ : Fin t => uniformWeight X)) (RootPartition.data χ) ≤
        manuscriptRootEta h →
      ∃ (j : Fin t) (L : Finset (Fin q)),
        ((Lᶜ).card : ℝ) * directedGuardDeficit q <
          104 * manuscriptRootEta h + 2 * directedGuardDeficit q ^ 2 ∧
        (∀ l ∈ L, 9 * directedGuardDeficit q / 10 < mass (uniformWeight X)
          (RootPartition.largeSection χ (uniformWeight X) j l)) ∧
        ∀ l l', l ≠ l' → Disjoint (RootPartition.largeSection χ (uniformWeight X) j l)
          (RootPartition.largeSection χ (uniformWeight X) j l') := by
  obtain ⟨S, hradius, _, _, _⟩ := general_face_selector_scalars (by omega) hkh hq
  let r := directedGuardDeficit q
  have hr : 0 < r := S.deficit_pos
  have hrsmall : r ≤ 1 / 100 := by
    have hh := S.deficit_small
    change r < 1 / 8388608 at hh
    linarith only [hh]
  have hξ : r ^ 3 ≤ directedClosureError q := by
    have hh := mul_le_mul_of_nonneg_right hrsmall (sq_nonneg r)
    change r ^ 3 ≤ r ^ 2 / 100
    nlinarith only [hh]
  have hη : manuscriptRootEta h ≤ shadowSelectorEta h := S.data_mass
  have hcover : 2 * manuscriptRootEta h + (q : ℝ) * r ^ 3 < 1 / 4 := by
    have hh := S.coverage
    have hmul := mul_le_mul_of_nonneg_left hξ (Nat.cast_nonneg q)
    linarith only [hh, hη, hmul]
  have hsec : 4 * r ^ 3 < 3 * r / 50 := by
    have hh := S.section_error
    change 4 * directedClosureError q < 3 * r / 50 at hh
    linarith only [hh, hξ]
  obtain ⟨N, hN, hrun⟩ := exists_product_root_concentration_order m q
    hr hradius (pow_pos hr 3) S.total_capacity hcover hsec
  refine ⟨N, hN, ?_⟩
  intro X instXFin instXDec t instTNonempty hn G χ hG hχ hW
  obtain ⟨j, L, hexc, hlarge, hdisjoint⟩ := hrun X t hn G χ hG hχ hW
  refine ⟨j, L, ?_, hlarge, hdisjoint⟩
  have hh := mul_le_mul_of_nonneg_right S.root_capacity.le (sq_nonneg r)
  have hbudget : (q : ℝ) * r ^ 3 ≤ r ^ 2 := by
    change (q : ℝ) * r * r ^ 2 ≤ 1 * r ^ 2 at hh
    nlinarith only [hh]
  change ((Lᶜ).card : ℝ) * r < 104 * manuscriptRootEta h + 2 * r ^ 2
  linarith only [hexc, hbudget]

end SingletonTransfer.KGraph
