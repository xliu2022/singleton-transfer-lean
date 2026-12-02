module

public import SingletonTransfer.Palette.LabelledPatternDeletion

/-! Genuine weighted deletion of any fixed labelled full-support rainbow pattern. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Palette

open WeightedPartite WeightedKernel

universe u
variable {k h : ℕ} {L : Type u}

/-- One deletion threshold works for every finite weighted host and every
host labelling. The output is an actual subpalette with no labelled map. -/
theorem exists_weighted_labelled_removal
    (P : Palette k (Fin h)) (hP : P.Rainbow) (hfull : P.FullTupleSupport)
    (hne : P.tuples.Nonempty) (hk : 3 ≤ k) (ℓ : Fin h → L)
    {a : ℝ} (ha : 0 < a) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ m : ℕ, ∀ μ : Fin m → ℝ,
      IsProbabilityWeight μ → ∀ Q : Palette k (Fin m), ∀ ρ : Fin m → L,
      labelledHomDensity P ℓ Q ρ μ ≤ δ →
        ∃ Q₀ : Palette k (Fin m), Q₀.tuples ⊆ Q.tuples ∧
          labelledHomCopies P ℓ Q₀ ρ = ∅ ∧
            mass (piWeight (fun _ : Fin k => μ)) (Q.tuples \ Q₀.tuples) ≤ a := by
  classical
  let b : ℝ := a / ((P.tuples.card : ℝ)+1)
  have hb : 0 < b := by dsimp [b]; positivity
  obtain ⟨δ, hδ, hremove⟩ := weightedRemoval (unorderedPattern P hP) hk
    (unorderedPattern_nonempty P hP hne) b hb
  refine ⟨δ, hδ, ?_⟩
  intro m μ hμ Q ρ hcopy
  let R := labelledPatternNetwork P ℓ Q ρ
  have hcopy' : copyDensity (unorderedPattern P hP) R μ ≤ δ := by
    rw [copyDensity_labelledPatternNetwork P hP hfull]
    exact hcopy
  obtain ⟨S, _hS, hfree, hcost⟩ := hremove m μ hμ R hcopy'
  let Q₀ := patternDelete P hP Q R S
  refine ⟨Q₀, patternDelete_subset P hP Q R S,
    labelledHomCopies_patternDelete_eq_empty P hP hfull ℓ Q ρ S hfree, ?_⟩
  have hformula : b * ((P.tuples.card : ℝ)+1) = a :=
    div_mul_cancel₀ a (by positivity)
  calc
    _ ≤ (P.tuples.card : ℝ) * editCost R S μ := mass_patternDelete_le P hP Q R S hμ
    _ ≤ (P.tuples.card : ℝ) * b := mul_le_mul_of_nonneg_left hcost (Nat.cast_nonneg _)
    _ ≤ a := by nlinarith only [hb, hformula]

end SingletonTransfer.Palette
