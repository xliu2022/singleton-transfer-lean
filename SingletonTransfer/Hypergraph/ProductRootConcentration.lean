module

public import SingletonTransfer.Hypergraph.ProductClosureParameters
public import SingletonTransfer.Hypergraph.ProductIndependentParameters
public import SingletonTransfer.Weighted.RootPartitionConcentration

/-! # The actual root concentration theorem for every finite dense product -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.KGraph

open WeightedKernel Reduced.Sampling

universe u

theorem exists_product_root_concentration_order (m q : ℕ) {r ξ η : ℝ}
    (hr : 0 < r) (hradius : r < productClosureRadius (1 / 2)) (hξ : 0 < ξ)
    (hcap : (q : ℝ) * (r + r ^ 2 / 100) < 1)
    (hcover : 2 * η + (q : ℝ) * ξ < 1 / 4) (hsmall : 4 * ξ < 3 * r / 50) :
    ∃ N : ℕ, 0 < N ∧
      ∀ (X : Type u) [Fintype X] [DecidableEq X] (t : ℕ) [Nonempty (Fin t)],
      N ≤ Fintype.card X → ∀ (G : Fin t → KGraph (m + 3) X)
      (χ : (Fin t → X) → Option (Fin q)),
      (∀ i, (G i).HasMinCodegree ((1 - r) * Fintype.card X)) →
      (∀ l, (pi G).Independent (RootPartition.fiber χ l)) →
      mass (piWeight (fun _ : Fin t => uniformWeight X)) (RootPartition.data χ) ≤ η →
      ∃ (j : Fin t) (L : Finset (Fin q)),
        ((Lᶜ).card : ℝ) * r < 104 * η + 2 * (q : ℝ) * ξ ∧
        (∀ l ∈ L, 9 * r / 10 < mass (uniformWeight X)
          (RootPartition.largeSection χ (uniformWeight X) j l)) ∧
        ∀ l l', l ≠ l' → Disjoint (RootPartition.largeSection χ (uniformWeight X) j l)
          (RootPartition.largeSection χ (uniformWeight X) j l') := by
  have hr12 : r < 1 / 12 := (lt_min_iff.mp hradius).1
  have hrhalf : r ≤ 1 / 2 := by linarith only [hr12]
  obtain ⟨N₁, hN₁, hI⟩ := exists_product_independent_order m hr hrhalf
  obtain ⟨N₂, _, hC⟩ := exists_product_closure_order m (by norm_num : (0 : ℝ) < 1 / 2) hr hradius hξ
  refine ⟨max N₁ N₂, hN₁.trans_le (le_max_left _ _), ?_⟩
  intro X instFin instDec t instNonempty hn G χ hG hχ hW
  have hn₁ : N₁ ≤ Fintype.card X := (le_max_left _ _).trans hn
  have hn₂ : N₂ ≤ Fintype.card X := (le_max_right _ _).trans hn
  let instX : Nonempty X := Fintype.card_pos_iff.mp (hN₁.trans_le hn₁)
  have hμ : Palette.IsProbabilityWeight (uniformWeight X) := isProbabilityWeight_uniformWeight
  have hrb : r ≤ r + r ^ 2 / 100 := le_add_of_nonneg_right (by positivity)
  have hroot : (q : ℝ) * r < 1 :=
    (mul_le_mul_of_nonneg_left hrb (Nat.cast_nonneg q)).trans_lt hcap
  have hs (l : Fin q) : mass (piWeight (fun _ : Fin t => uniformWeight X)) (RootPartition.fiber χ l) ≤
      r + r ^ 2 / 100 := hI X t hn₁ G _ hG (hχ l)
  have hc (l : Fin q) (hl : r / 2 ≤
      mass (piWeight (fun _ : Fin t => uniformWeight X)) (RootPartition.fiber χ l)) :
      ∃ (i : Fin t) (D : Finset X), mass (uniformWeight X) D ≤ r ∧
        ∀ a, a ∉ D → coordinateMean (fun _ : Fin t => uniformWeight X)
          (indicator (RootPartition.fiber χ l)) i a ≤ ξ := by
    obtain ⟨i, a, _, hD, hout⟩ := hC X t hn₂ G (RootPartition.fiber χ l) hG (hχ l)
      (by linarith only [hl])
    exact ⟨i, ((G i).neighbors (InjectionChannel.used a))ᶜ, hD, hout⟩
  have hcover' : 2 * mass (piWeight (fun _ : Fin t => uniformWeight X)) (RootPartition.data χ) +
      (Fintype.card (Fin q) : ℝ) * ξ < 1 / 4 := by
    rw [Fintype.card_fin]
    linarith only [hW, hcover]
  obtain ⟨j, L, hbudget, hlarge, hdisjoint⟩ := RootPartition.exists_concentrated_root_coordinate χ hμ
    hr hrb hξ.le (by simpa only [Fintype.card_fin] using hcap)
    (by simpa only [Fintype.card_fin] using hroot) hs hc hcover' hsmall
  refine ⟨j, L, ?_, hlarge, hdisjoint⟩
  rw [Fintype.card_fin] at hbudget
  linarith only [hbudget, hW]

end SingletonTransfer.KGraph
