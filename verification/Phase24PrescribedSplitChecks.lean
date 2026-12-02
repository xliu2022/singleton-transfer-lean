module

public import SingletonTransfer.Regularity.UniformColourApproximation

/-!
Boundary checks for zero-probability colours, empty sources with no colours,
and an output regularity request depending on the already chosen colour count.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.Phase24PrescribedSplitChecks

open scoped BigOperators
open RandomSplit FacePartition

attribute [local instance] Classical.propDecidable

private def weights : Fin 3 → ℝ := ![0, 1 / 3, 2 / 3]

private theorem weights_probability : Palette.IsProbabilityWeight weights := by
  constructor
  · intro i
    fin_cases i <;> norm_num [weights]
  · norm_num [weights, Fin.sum_univ_succ]

example :
    (∑ χ : Fin 2 → Fin 3, colourCount χ Finset.univ 0 * ∏ i, weights (χ i)) = 0 ∧
    (∑ χ : Fin 2 → Fin 3, colourCount χ Finset.univ 1 * ∏ i, weights (χ i)) = 2 / 3 := by
  constructor
  · simpa [weights] using mean_colourCount_weighted weights weights_probability
      (Finset.univ : Finset (Fin 2)) 0
  · convert mean_colourCount_weighted weights weights_probability
      (Finset.univ : Finset (Fin 2)) 1 using 1
    norm_num [weights]

example : ∃ χ : (∅ : Finset ℕ) → Fin 0,
    ∀ c, (cell ∅ χ c).card = 0 := by
  obtain ⟨χ, hsize, _⟩ := exists_prescribed_split_test_counts (q := 0)
    (∅ : Finset ℕ) (fun _ => 0) (by simp)
    (fun _ : Fin 1 => ({1} : Finset ℕ)) (η := 0) (by norm_num)
    (by intro h; exact (Finset.not_nonempty_empty h).elim)
  exact ⟨χ, hsize⟩

example : ∃ M : ℕ, 0 < M ∧ 8 ≤ M ∧ 6 ∣ M ∧
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
      ∀ (V : Fin 3 → Type) [∀ i, Fintype (V i)],
        (∀ i, Fintype.card (V i) ≤ n) →
        ∀ (e : Face 2 (Fin 3)) (Ω : Finset (LocalVertices V e.val)),
          (1 / 4 : ℝ) * (n : ℝ) ^ 2 ≤ Ω.card → ∀ f : Ω → Fin 2,
            (∀ i, RegularOn (cell Ω f i) Ω (FaceTest 1 e)
              (relativeDensity (cell Ω f i) Ω) δ) →
            ∃ (g : Ω → Fin M) (decode : Fin M → Fin 2),
              (∀ j, (cell Ω g j).card = equitableTarget Ω.card M j) ∧
              (∀ j, RegularOn (cell Ω g j) Ω (FaceTest 1 e)
                (M : ℝ)⁻¹ (1 / ((M : ℝ) + 1))) ∧
              (∀ j, (cell Ω g j).Nonempty) ∧
              ((changedLabels f (decode ∘ g)).card : ℝ) ≤ (1 / 10 : ℝ) * Ω.card := by
  obtain ⟨M, hM, hM₀, hdiv, h⟩ := exists_divisible_colour_approximation_parameters
    2 2 8 6 1 (Fin 3) (by norm_num) (by norm_num) (by norm_num)
      (ν := 1 / 10) (ρ := 1 / 4) (by norm_num) (by norm_num)
  obtain ⟨δ, hδ, N, hN, hsplit⟩ := h (1 / ((M : ℝ) + 1)) (by positivity)
  exact ⟨M, hM, hM₀, hdiv, δ, hδ, N, hN, hsplit⟩

end SingletonTransfer.Regularity.Phase24PrescribedSplitChecks
