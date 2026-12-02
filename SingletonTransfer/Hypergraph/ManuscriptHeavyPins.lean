module

public import SingletonTransfer.Hypergraph.HeavyPinsConcentration
public import SingletonTransfer.Weighted.ClosureSamplingBudget

/-! # Manuscript Lemma 4.14 with its original parameter order

The radius is fixed by the heaviness threshold. The order is then chosen
before the number of product factors and the actual graphs. Once a set of
`k` different heavy pins exists, the conclusion covers every heavy pin.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.KGraph

open WeightedKernel Reduced.Sampling

def heavyPinRadius (τ : ℝ) : ℝ := min (1 / 12) (τ / 8)

theorem heavyPinRadius_pos {τ : ℝ} (hτ : 0 < τ) : 0 < heavyPinRadius τ :=
  lt_min (by norm_num) (by positivity)

universe u v

theorem exists_heavy_pin_concentration_order (k : ℕ) (hk : 3 ≤ k)
    {τ r : ℝ} (hτ : 0 < τ) (hr : 0 < r) (hrr : r < heavyPinRadius τ) :
    ∃ N : ℕ, 0 < N ∧
      ∀ (I : Type u) [Fintype I] [DecidableEq I] [Nonempty I],
      ∀ (X : Type v) [Fintype X] [DecidableEq X], N ≤ Fintype.card X →
      ∀ (G : I → KGraph k X) (U : Finset (I → X)),
      (∀ i, (G i).HasMinCodegree ((1 - r) * Fintype.card X)) →
      (pi G).Independent U →
      ∀ pins : Fin k ↪ I × X,
      (∀ p, τ ≤ coordinateMean (fun _ : I => uniformWeight X)
        (indicator U) (pins p).1 (pins p).2) →
      ∃ i : I, (∀ p, (pins p).1 = i) ∧
        ∀ j a, τ ≤ coordinateMean (fun _ : I => uniformWeight X)
          (indicator U) j a → j = i := by
  obtain ⟨e, he, hbudget⟩ := exists_closure_sampling_tolerance (k - 3)
    (by norm_num : (0 : ℝ) < 1) hτ (by norm_num : (0 : ℝ) < 1)
  obtain ⟨N, hN, hNk, hsample⟩ := exists_uniform_sampling_order k he
  refine ⟨N, hN, ?_⟩
  intro I instIFin instIDec instINonempty X instXFin instXDec hn G U hG hU pins hheavy
  have hnpos : 0 < Fintype.card X := hN.trans_le hn
  have hnk : 4 * k ≤ Fintype.card X := hNk.trans hn
  obtain ⟨hδ, hδe⟩ := hsample (Fintype.card X) hn
  obtain ⟨_, _, _, hpinerror, hpinbudget, _⟩ := hbudget _ hδ hδe
  have hexponent : k - 3 + 1 = k - 2 := by omega
  rw [hexponent] at hpinbudget
  have hr3 : r ≤ 1 / 3 := by
    have hh := (lt_min_iff.mp hrr).1
    linarith only [hh]
  have hrt : r < τ / 8 := (lt_min_iff.mp hrr).2
  let p₀ : Fin k := ⟨0, by omega⟩
  let p₁ : Fin k := ⟨1, by omega⟩
  have hne : p₁ ≠ p₀ := by intro h; have := congrArg Fin.val h; simp [p₀, p₁] at this
  have heq (p q : Fin k) : (pins p).1 = (pins q).1 :=
    hU.heavy_pins_coordinate_eq hG hr hr3 hτ hrt hnpos hnk pins hheavy
      hpinerror hpinbudget p q
  refine ⟨(pins p₁).1, fun p => heq p p₁, ?_⟩
  intro j a hja
  by_cases hz : (j, a) ∈ Set.range pins
  · obtain ⟨p, hp⟩ := hz
    exact (congrArg Prod.fst hp).symm.trans (heq p p₁)
  · classical
    let pins' := pins.setValue p₀ (j, a)
    have hnot (p : Fin k) : pins p ≠ (j, a) := fun hh => hz ⟨p, hh⟩
    have hnew : ∀ p, τ ≤ coordinateMean (fun _ : I => uniformWeight X)
        (indicator U) (pins' p).1 (pins' p).2 := by
      intro p
      by_cases hp : p = p₀
      · subst p
        have hpval : pins' p₀ = (j, a) := Function.Embedding.setValue_eq _ _ _
        rw [hpval]
        exact hja
      · have hpval : pins' p = pins p :=
          Function.Embedding.setValue_eq_of_ne hp (hnot p)
        rw [hpval]
        exact hheavy p
    have hh := hU.heavy_pins_coordinate_eq hG hr hr3 hτ hrt hnpos hnk pins' hnew
      hpinerror hpinbudget p₀ p₁
    simpa only [pins', Function.Embedding.setValue_eq,
      Function.Embedding.setValue_eq_of_ne hne (hnot p₁)] using hh

end SingletonTransfer.KGraph
