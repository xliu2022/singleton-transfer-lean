module

public import SingletonTransfer.Hypergraph.ManyProductHeavyPins
public import SingletonTransfer.Hypergraph.HeavyPinsConcentration
public import SingletonTransfer.Hypergraph.ExactCoordinateClosure

/-!
# Closure cylinders with the sharp anchor moment error

All hypotheses below are original minimum codegrees and explicit scalar
inequalities. The heavy values, their common coordinate, and the small
co-neighborhood are constructed from the given independent set.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.KGraph

open WeightedKernel Reduced.Sampling InjectionChannel

universe u

variable {X : Type u} [Fintype X] [DecidableEq X] {m t : ℕ} [Nonempty (Fin t)]

theorem Independent.exists_product_closure_cylinder_exact_tail
    {G : Fin t → KGraph (m + 3) X} {U : Finset (Fin t → X)}
    (hU : (pi G).Independent U) {r ε s₀ τ ξ : ℝ}
    (hr : 0 < r) (hrsmall : 3 * r ≤ 1 / 4) (hε : 0 ≤ ε) (hτ : 0 < τ) (hξ : 0 < ξ)
    (hrt : r < τ / 8)
    (hG : ∀ i, (G i).HasMinCodegree ((1 - r) * Fintype.card X))
    (hnk : 4 * (m + 3) ≤ Fintype.card X)
    (herr : ∀ j ≤ m + 1, error (Fin j) X ≤ ε)
    (hlarge : 1024 * (3 * r) ^ 2 ≤ s₀)
    (hsmall₁ : ((m + 1 : ℕ) : ℝ) * ε ≤ s₀ ^ (m + 1) / 2)
    (hsmall₂ : 128 * ε ^ 2 ≤ s₀ ^ (m + 2))
    (hthreshold : τ ≤ (1 / 64 : ℝ) * (s₀ / (3 * r)) ^ (3 / 2 : ℝ))
    (hdelete : s₀ + ((m + 3 : ℕ) : ℝ) / Fintype.card X ≤
      mass (piWeight (fun _ : Fin t => uniformWeight X)) U)
    (hpinerror : 2 * ((m + 3 : ℕ) : ℝ) / Fintype.card X ≤ τ / 4)
    (hpinbudget : 2 * (2 * ((m + 3 : ℕ) : ℝ) / Fintype.card X) ^ 2 / (τ / 4) ^ 2 <
      (τ - 2 * ((m + 3 : ℕ) : ℝ) / Fintype.card X) ^ (m + 3 - 2) -
        ((m + 3 - 2 : ℕ) : ℝ) * (2 * ((m + 3 : ℕ) : ℝ) / Fintype.card X))
    (hclosurebudget : (m : ℝ) * ε + 8 * ε ^ 2 / τ < ξ * τ ^ m) :
    ∃ (i : Fin t) (a : Fin (m + 2) ↪ X),
      (∀ j, τ ≤ coordinateMean (fun _ : Fin t => uniformWeight X) (indicator U) i (a j)) ∧
      mass (uniformWeight X) ((G i).neighbors (used a))ᶜ ≤ r ∧
      ∀ c, c ∉ ((G i).neighbors (used a))ᶜ →
        coordinateMean (fun _ : Fin t => uniformWeight X) (indicator U) i c ≤ ξ := by
  have hn : 0 < Fintype.card X := by omega
  have hm : m + 1 < Fintype.card X := by omega
  have horder : 2 * (m + 1) ≤ Fintype.card X := by omega
  have hr3 : r ≤ 1 / 3 := by linarith only [hrsmall]
  obtain ⟨pins, hpins⟩ := hU.exists_many_product_heavy_pins hr hrsmall hε hτ hG hm horder
    herr hlarge hsmall₁ hsmall₂ hthreshold hdelete
  obtain ⟨i, hi⟩ := hU.heavy_pins_one_coordinate (by omega) hG hr hr3 hτ hrt hn hnk
    pins hpins hpinerror hpinbudget
  let e : Fin (m + 3) ↪ X := ⟨fun j => (pins j).2, by
    intro j l hjl
    apply pins.injective
    exact Prod.ext ((hi j).trans (hi l).symm) hjl⟩
  let a : Fin (m + 2) ↪ X := (Fin.castLEEmb (by omega : m + 2 ≤ m + 3)).trans e
  have ha (j : Fin (m + 2)) : τ ≤
      coordinateMean (fun _ : Fin t => uniformWeight X) (indicator U) i (a j) := by
    have h := hpins ((Fin.castLEEmb (by omega : m + 2 ≤ m + 3)) j)
    rw [hi] at h
    exact h
  refine ⟨i, a, ha, (hG i).heavy_closure_mass hn a, ?_⟩
  intro c hc
  have hcross : 36 * r ^ 2 < τ ^ 2 := by nlinarith only [hrt, hr, hτ]
  have hexact (j : ℕ) (hj : j ≤ m + 1) : exactError j (Fintype.card X) ≤ ε :=
    (exactError_le_error j (hj.trans_lt hm)).trans (herr j hj)
  exact hU.section_small_outside_heavy_closure_exact i a hr hr3 hε hτ hξ hG hm hexact ha hcross
    hclosurebudget c (by simpa only [Finset.mem_compl, not_not] using hc)

end SingletonTransfer.KGraph
