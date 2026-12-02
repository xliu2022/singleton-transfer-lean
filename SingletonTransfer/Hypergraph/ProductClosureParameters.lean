module

public import SingletonTransfer.Hypergraph.ProductRootClosure
public import SingletonTransfer.Weighted.ClosureSamplingBudget

/-!
# Uniform parameter order for actual product closure cylinders

The radius and heavy-section threshold are chosen before the deficit and
the requested outside-section error. The resulting class-order cutoff is
chosen before the number of factors and before every actual input graph.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.KGraph

open WeightedKernel Reduced.Sampling InjectionChannel

universe u

def productClosureThreshold (σ : ℝ) : ℝ := (1 / 128 : ℝ) * (σ / 6) ^ (3 / 2 : ℝ)

def productClosureRadius (σ : ℝ) : ℝ :=
  min (1 / 12) (min (σ / 18432) (productClosureThreshold σ / 8))

theorem productClosureThreshold_pos {σ : ℝ} (hσ : 0 < σ) : 0 < productClosureThreshold σ := by
  unfold productClosureThreshold
  positivity

theorem productClosureRadius_pos {σ : ℝ} (hσ : 0 < σ) : 0 < productClosureRadius σ := by
  unfold productClosureRadius
  exact lt_min (by norm_num) (lt_min (by positivity)
    (div_pos (productClosureThreshold_pos hσ) (by norm_num)))

theorem exists_product_closure_order (m : ℕ) {σ r ξ : ℝ}
    (hσ : 0 < σ) (hr : 0 < r) (hradius : r < productClosureRadius σ) (hξ : 0 < ξ) :
    ∃ N : ℕ, 0 < N ∧
      ∀ (X : Type u) [Fintype X] [DecidableEq X] (t : ℕ) [Nonempty (Fin t)],
      N ≤ Fintype.card X → ∀ (G : Fin t → KGraph (m + 3) X) (U : Finset (Fin t → X)),
      (∀ i, (G i).HasMinCodegree ((1 - r) * Fintype.card X)) →
      (pi G).Independent U → σ * r ≤ mass (piWeight (fun _ : Fin t => uniformWeight X)) U →
      ∃ (i : Fin t) (a : Fin (m + 2) ↪ X),
        (∀ j, productClosureThreshold σ ≤
          coordinateMean (fun _ : Fin t => uniformWeight X) (indicator U) i (a j)) ∧
        mass (uniformWeight X) ((G i).neighbors (used a))ᶜ ≤ r ∧
        ∀ c, c ∉ ((G i).neighbors (used a))ᶜ →
          coordinateMean (fun _ : Fin t => uniformWeight X) (indicator U) i c ≤ ξ := by
  let τ := productClosureThreshold σ
  let s := σ * r / 2
  have hτ : 0 < τ := productClosureThreshold_pos hσ
  have hs : 0 < s := by dsimp [s]; positivity
  have hrad := lt_min_iff.mp hradius
  have hrsmall : 3 * r ≤ 1 / 4 := by
    have hh : r < 1 / 12 := hrad.1
    linarith only [hh]
  have hrσ : r < σ / 18432 := (lt_min_iff.mp hrad.2).1
  have hrt : r < τ / 8 := (lt_min_iff.mp hrad.2).2
  have hlarge : 1024 * (3 * r) ^ 2 ≤ s := by
    have hh := mul_le_mul_of_nonneg_right hrσ.le hr.le
    dsimp only [s]
    nlinarith only [hh]
  have hthreshold : τ ≤ (1 / 64 : ℝ) * (s / (3 * r)) ^ (3 / 2 : ℝ) := by
    have he : s / (3 * r) = σ / 6 := by
      dsimp only [s]
      field_simp
      ring
    rw [he]
    have hn : 0 ≤ (σ / 6) ^ (3 / 2 : ℝ) := Real.rpow_nonneg (by positivity) _
    dsimp only [τ, productClosureThreshold]
    nlinarith only [hn]
  obtain ⟨e, he, hbudget⟩ := exists_closure_sampling_tolerance m hs hτ hξ
  obtain ⟨N, hN, hNlarge, hNerror⟩ := exists_uniform_sampling_order (m + 3) he
  refine ⟨N, hN, ?_⟩
  intro X instFin instDec t instNonempty hn G U hG hU hmass
  let δ : ℝ := 2 * ((m + 3 : ℕ) : ℝ) / Fintype.card X
  obtain ⟨hδ0, hδe⟩ := hNerror (Fintype.card X) hn
  obtain ⟨hδs, hsmall₁, hsmall₂, hpinerror, hpinbudget, hclosurebudget⟩ :=
    hbudget δ hδ0 hδe
  have hnk : 4 * (m + 3) ≤ Fintype.card X := hNlarge.trans hn
  have herr : ∀ j ≤ m + 1, error (Fin j) X ≤ δ := by
    intro j hj
    have hjn : Fintype.card (Fin j) < Fintype.card X := by simp only [Fintype.card_fin]; omega
    have hjn2 : 2 * Fintype.card (Fin j) ≤ Fintype.card X := by simp only [Fintype.card_fin]; omega
    have hh := error_le_two_card_div (X := X) hjn hjn2
    rw [Fintype.card_fin] at hh
    exact hh.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (show j ≤ m + 3 by omega)) (by norm_num))
      (Nat.cast_nonneg _))
  have hdelete : s + ((m + 3 : ℕ) : ℝ) / Fintype.card X ≤
      mass (piWeight (fun _ : Fin t => uniformWeight X)) U := by
    change 2 * ((m + 3 : ℕ) : ℝ) / Fintype.card X ≤ s at hδs
    rw [mul_div_assoc] at hδs
    dsimp only [s]
    have hd : 0 ≤ ((m + 3 : ℕ) : ℝ) / Fintype.card X := by positivity
    change 2 * (((m + 3 : ℕ) : ℝ) / Fintype.card X) ≤ σ * r / 2 at hδs
    linarith only [hmass, hδs, hd]
  apply hU.exists_product_closure_cylinder hr hrsmall hδ0 hτ hξ hrt hG hnk herr
    hlarge hsmall₁ hsmall₂ hthreshold hdelete hpinerror
  · have heq : m + 3 - 2 = m + 1 := by omega
    simpa only [heq] using hpinbudget
  · exact hclosurebudget

end SingletonTransfer.KGraph
