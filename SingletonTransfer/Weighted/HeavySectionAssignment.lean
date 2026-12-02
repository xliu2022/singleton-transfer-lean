module

public import SingletonTransfer.Weighted.HeavyAssignments

/-!
# Heavy root assignments before choosing whole shadow slices

Only full-product independence is needed to choose an anchor. This keeps
the conclusion usable when different colors in one factor need not
cooccur, and the subsequent slice is a set rather than a singleton.
-/

@[expose] public section

namespace SingletonTransfer.WeightedKernel

universe u v w
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
  {X : ι → Type v} [∀ i, Fintype (X i)]
  {Z : Type w}

theorem exists_heavy_section_assignment {μ : ∀ i, X i → ℝ}
    {K : ∀ i, X i → X i → ℝ} {r δ M : ℝ}
    (hμ : ∀ i, Palette.IsProbabilityWeight (μ i))
    (hK : ∀ i, DoublyStochastic (μ i) (K i)) (hKpos : ∀ i x y, 0 ≤ K i x y)
    (hmean : ∀ i, MeanZeroBound (μ i) (K i) r) (hr : 0 < r)
    (F : Z → Finset (∀ i, X i))
    (hind : ∀ z, ∀ x ∈ F z, ∀ y ∈ F z, piKernel K x y = 0)
    (hcut : 24 * r ^ 2 ≤ δ)
    (hsize : ∀ a : ℝ, δ < a → M ≤ (1 / 4 : ℝ) * (a / r) ^ (3 / 2 : ℝ)) :
    ∃ assign : Z → Option (Σ i, X i),
      (∀ z, assign z = none → mass (piWeight μ) (F z) ≤ δ) ∧
      (∀ z i a, assign z = some ⟨i, a⟩ → δ < mass (piWeight μ) (F z)) ∧
      ∀ z i a, assign z = some ⟨i, a⟩ →
        M ≤ mass (piWeight (fun j : {j // j ≠ i} => μ j)) (coordinateSection (F z) i a) := by
  classical
  have hex (z : Z) (hz : δ < mass (piWeight μ) (F z)) :
      ∃ p : Σ i, X i, M ≤ mass (piWeight (fun j : {j // j ≠ p.1} => μ j))
        (coordinateSection (F z) p.1 p.2) := by
    obtain ⟨i, a, ha⟩ := exists_heavy_coordinate_section hμ hK hKpos hmean hr
      (F z) (hind z) (hcut.trans hz.le)
    refine ⟨⟨i, a⟩, ?_⟩
    rw [mass_coordinateSection hμ]
    exact (hsize _ hz).trans ha
  let pick (z : Z) (hz : δ < mass (piWeight μ) (F z)) := Classical.choose (hex z hz)
  have hpick (z : Z) (hz : δ < mass (piWeight μ) (F z)) :
      M ≤ mass (piWeight (fun j : {j // j ≠ (pick z hz).1} => μ j))
        (coordinateSection (F z) (pick z hz).1 (pick z hz).2) := Classical.choose_spec (hex z hz)
  let assign : Z → Option (Σ i, X i) :=
    fun z => if hz : δ < mass (piWeight μ) (F z) then some (pick z hz) else none
  have hselected (z : Z) (p : Σ i, X i) (hz : assign z = some p) :
      δ < mass (piWeight μ) (F z) ∧
      M ≤ mass (piWeight (fun j : {j // j ≠ p.1} => μ j)) (coordinateSection (F z) p.1 p.2) := by
    by_cases hh : δ < mass (piWeight μ) (F z)
    · have he : pick z hh = p := by
        simpa only [assign, dite_eq_left hh, Option.some.injEq] using hz
      subst p
      exact ⟨hh, hpick z hh⟩
    · simp only [assign, dite_eq_right hh] at hz
      cases hz
  refine ⟨assign, ?_, (fun z i a hz => (hselected z ⟨i, a⟩ hz).1),
    fun z i a hz => (hselected z ⟨i, a⟩ hz).2⟩
  intro z hz
  by_contra hh
  have ht := lt_of_not_ge hh
  simp only [assign, dite_eq_left ht] at hz
  cases hz

end SingletonTransfer.WeightedKernel
