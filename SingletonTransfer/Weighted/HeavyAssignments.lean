module

public import SingletonTransfer.Theorems.HeavySection
public import SingletonTransfer.Weighted.ProductIndependentSets
public import SingletonTransfer.Weighted.SetSections

/-!
# Assigning a heavy fiber to one coordinate slice

Each heavy independent fiber has a section of prescribed positive mass.
Cross-independence of its other sections bounds the mass outside that slice.
The assignment retains the number of fibers, including repeated slice choices.
-/

@[expose] public section

namespace SingletonTransfer.WeightedKernel

open scoped BigOperators

universe u v w
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
  {X : ι → Type v} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
  {Z : Type w}

/-- Choose one slice for every fiber above the mass cutoff. The other fibers
remain unassigned; no distinctness of the chosen slices is imposed. -/
theorem exists_heavy_slice_assignment {μ : ∀ i, X i → ℝ}
    {K : ∀ i, X i → X i → ℝ} {ρ δ M : ℝ}
    (hμ : ∀ i, Palette.IsProbabilityWeight (μ i))
    (hK : ∀ i, DoublyStochastic (μ i) (K i))
    (hKpos : ∀ i x y, 0 ≤ K i x y)
    (hρ : ∀ i, MeanZeroBound (μ i) (K i) ρ) (hρpos : 0 < ρ)
    (F : Z → Finset (∀ i, X i))
    (hind : ∀ z, ∀ x ∈ F z, ∀ y ∈ F z, piKernel K x y = 0)
    (hcross : ∀ z i a b, a ≠ b →
      ∀ x ∈ coordinateSection (F z) i a, ∀ y ∈ coordinateSection (F z) i b,
        piKernel (fun j : {j // j ≠ i} => K j) x y = 0)
    (hcut : 24 * ρ ^ 2 ≤ δ) (hM : 0 < M)
    (hsize : ∀ α : ℝ, δ < α → M ≤ (1 / 4 : ℝ) * (α / ρ) ^ (3 / 2 : ℝ)) :
    ∃ assign : Z → Option (Σ i, X i),
      (∀ z, assign z = none → mass (piWeight μ) (F z) ≤ δ) ∧
      (∀ z i a, assign z = some ⟨i, a⟩ →
        M ≤ mass (piWeight (fun j : {j // j ≠ i} => μ j))
          (coordinateSection (F z) i a)) ∧
      ∀ z i a, assign z = some ⟨i, a⟩ →
        mass (piWeight μ) ((F z).filter fun x => x i ≠ a) ≤ ρ ^ 2 / M := by
  classical
  have hex (z : Z) (hz : δ < mass (piWeight μ) (F z)) :
      ∃ p : Σ i, X i,
        M ≤ mass (piWeight (fun j : {j // j ≠ p.1} => μ j))
          (coordinateSection (F z) p.1 p.2) := by
    obtain ⟨i, a, ha⟩ := exists_heavy_coordinate_section hμ hK hKpos hρ hρpos
      (F z) (hind z) (hcut.trans hz.le)
    refine ⟨⟨i, a⟩, ?_⟩
    rw [mass_coordinateSection hμ]
    exact (hsize _ hz).trans ha
  let pick (z : Z) (hz : δ < mass (piWeight μ) (F z)) := Classical.choose (hex z hz)
  have hpick (z : Z) (hz : δ < mass (piWeight μ) (F z)) :
      M ≤ mass (piWeight (fun j : {j // j ≠ (pick z hz).1} => μ j))
        (coordinateSection (F z) (pick z hz).1 (pick z hz).2) :=
    Classical.choose_spec (hex z hz)
  let assign : Z → Option (Σ i, X i) :=
    fun z => if hz : δ < mass (piWeight μ) (F z) then some (pick z hz) else none
  have hselected (z : Z) (p : Σ i, X i) (hz : assign z = some p) :
      M ≤ mass (piWeight (fun j : {j // j ≠ p.1} => μ j))
        (coordinateSection (F z) p.1 p.2) := by
    by_cases hh : δ < mass (piWeight μ) (F z)
    · have he : pick z hh = p := by
        simpa only [assign, dite_eq_left hh, Option.some.injEq] using hz
      subst p
      exact hpick z hh
    · simp only [assign, dite_eq_right hh] at hz
      cases hz
  refine ⟨assign, ?_, ?_, ?_⟩
  · intro z hz
    by_contra hh
    have ht := lt_of_not_ge hh
    simp only [assign, dite_eq_left ht] at hz
    cases hz
  · intro z i a hz
    exact hselected z ⟨i, a⟩ hz
  · intro z i a hz
    have hsection := hselected z ⟨i, a⟩ hz
    have hpos := hM.trans_le hsection
    apply mass_off_coordinate_le hμ (F z) i a (div_nonneg (sq_nonneg _) hM.le)
    intro b hba
    exact (cross_mass_le_pi (fun j : {j // j ≠ i} => hμ j)
      (fun j => hK j) (fun j => hKpos j) (fun j => hρ j)
      (coordinateSection (F z) i a) (coordinateSection (F z) i b)
      (hcross z i a b hba.symm) hpos).trans
      (div_le_div_of_nonneg_left (sq_nonneg _) hM hsection)

end SingletonTransfer.WeightedKernel
