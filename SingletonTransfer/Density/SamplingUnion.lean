module

public import SingletonTransfer.Density.SamplingCounting
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Analysis.Complex.Exponential

/-! The finite union argument converting pair estimates into one injective sample. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.SamplingProbability

open Finset

universe u v

theorem finiteProb_or_le {Ω : Type u} [Fintype Ω] [DecidableEq Ω]
    (P Q : Ω → Prop) [DecidablePred P] [DecidablePred Q] :
    finiteProb (fun x => P x ∨ Q x) ≤ finiteProb P + finiteProb Q := by
  have hu : (Finset.univ.filter (fun x => P x ∨ Q x)) =
      (Finset.univ.filter P) ∪ (Finset.univ.filter Q) := by
    ext x
    simp
  unfold finiteProb
  rw [hu, ← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_union_le (Finset.univ.filter P) (Finset.univ.filter Q)

/-- A pairwise collision estimate and a pairwise deficit estimate produce one
sample that is injective and satisfies every neighborhood lower bound. -/
theorem exists_injective_sample_of_pair_bounds
    {V : Type v} [Fintype V] [DecidableEq V] [Nonempty V]
    (A : V → V → Finset V) (m : ℕ) {a ε : ℝ}
    (hprob : (m : ℝ)^2 * (Real.exp (-ε^2 * (m : ℝ) / 2) +
      1 / (Fintype.card V : ℝ)) < 1)
    (hcollision : ∀ i j : Fin m, i ≠ j →
      finiteProb (fun f : Fin m → V => f i = f j) ≤ 1 / (Fintype.card V : ℝ))
    (hdeficit : ∀ i j : Fin m, i ≠ j →
      finiteProb (fun f : Fin m → V => f i ≠ f j ∧
        ((Finset.univ.filter (fun k => f k ∈ A (f i) (f j))).card : ℝ) <
          (a-ε) * (m : ℝ)) ≤ Real.exp (-ε^2 * (m : ℝ) / 2)) :
    ∃ f : Fin m ↪ V, ∀ i j, i ≠ j →
      (a-ε) * (m : ℝ) ≤
        ((Finset.univ.filter (fun k => f k ∈ A (f i) (f j))).card : ℝ) := by
  classical
  let P : (Fin m × Fin m) → (Fin m → V) → Prop := fun p f =>
    p.1 ≠ p.2 ∧ (f p.1 = f p.2 ∨
      ((Finset.univ.filter (fun k => f k ∈ A (f p.1) (f p.2))).card : ℝ) <
        (a-ε) * (m : ℝ))
  have hP : ∀ p, finiteProb (P p) ≤
      Real.exp (-ε^2 * (m : ℝ) / 2) + 1 / (Fintype.card V : ℝ) := by
    rintro ⟨i,j⟩
    by_cases hij : i = j
    · simp only [P, hij, ne_eq, not_true_eq_false, false_and, finiteProb,
        Finset.filter_false, Finset.card_empty, Nat.cast_zero, zero_div]
      positivity
    · have hsub : finiteProb (P (i,j)) ≤
          finiteProb (fun f : Fin m → V => f i = f j ∨
            (f i ≠ f j ∧ ((Finset.univ.filter (fun k => f k ∈ A (f i) (f j))).card : ℝ) <
              (a-ε)*(m:ℝ))) := by
        apply finiteProb_mono
        intro f hf
        rcases hf.2 with heq | hlt
        · exact Or.inl heq
        · by_cases heq : f i = f j
          · exact Or.inl heq
          · exact Or.inr ⟨heq,hlt⟩
      have hunion := finiteProb_or_le (fun f : Fin m → V => f i = f j)
        (fun f : Fin m → V => f i ≠ f j ∧
          ((Finset.univ.filter (fun k => f k ∈ A (f i) (f j))).card : ℝ) < (a-ε)*(m:ℝ))
      have hc := hcollision i j hij
      have hd := hdeficit i j hij
      linarith
  have hbudget : (Fintype.card (Fin m × Fin m) : ℝ) *
      (Real.exp (-ε^2 * (m : ℝ) / 2) + 1 / (Fintype.card V : ℝ)) < 1 := by
    simpa [Fintype.card_prod, pow_two] using hprob
  obtain ⟨f,hf⟩ := exists_avoiding_of_bound P hP hbudget
  have hinj : Function.Injective f := by
    intro i j heq
    by_contra hij
    exact hf (i,j) ⟨hij, Or.inl heq⟩
  refine ⟨⟨f,hinj⟩, ?_⟩
  intro i j hij
  apply le_of_not_gt
  intro hlt
  exact hf (i,j) ⟨hij, Or.inr hlt⟩

end SingletonTransfer.SamplingProbability
