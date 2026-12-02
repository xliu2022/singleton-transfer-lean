module

public import SingletonTransfer.Reduced.ConditionalSamplingBounds

/-!
# Three finite families of constraints on one new sample

The families respectively preserve old sampled degrees, limit the number
of newly bad original colors, and keep every new occurrence outside the
previously bad color sets. Their combined failure bound is independent of
the sizes of the original color classes.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Reduced.Sampling

open scoped BigOperators
open SamplingProbability

universe u v w z l
variable {V : Type u} {A : Type v} {B : Type w} {D : Type z} {C : B → Type l}
  [Fintype V] [Nonempty V] [Fintype A] [Fintype B] [Fintype D]
  [∀ b, Fintype (C b)] [∀ b, Nonempty (C b)] {t : ℕ}

attribute [local instance] Classical.propDecidable

def ConditionalSampleGood (f : A → V → ℝ) (g : ∀ b, C b → V → ℝ)
    (H : D → V → Prop) (δ η : ℝ) (σ : Fin t → V) : Prop :=
  (∀ a, average (f a) - δ < average (f a ∘ σ)) ∧
  (∀ b, finiteProb (fun c => average (g b c ∘ σ) ≤ average (g b c) - δ) < η) ∧
  ∀ d j, ¬ H d (σ j)

theorem conditionalSampleGood_failure_le
    (f : A → V → ℝ) (g : ∀ b, C b → V → ℝ) (H : D → V → Prop)
    (hf : ∀ a v, f a v ∈ Set.Icc (0 : ℝ) 1)
    (hg : ∀ b c v, g b c v ∈ Set.Icc (0 : ℝ) 1)
    (ht : 0 < t) {δ η β : ℝ} (hδ : 0 ≤ δ) (hη : 0 < η)
    (hH : ∀ d, finiteProb (H d) ≤ β) :
    finiteProb (fun σ : Fin t → V => ¬ ConditionalSampleGood f g H δ η σ) ≤
      (Fintype.card A : ℝ) * Real.exp (-2 * δ ^ 2 * t) +
      (Fintype.card B : ℝ) * (Real.exp (-2 * δ ^ 2 * t) / η) +
      (Fintype.card D : ℝ) * t * β := by
  classical
  let E₁ (σ : Fin t → V) : Prop := ∃ a, average (f a ∘ σ) ≤ average (f a) - δ
  let E₂ (σ : Fin t → V) : Prop := ∃ b,
    η ≤ finiteProb (fun c => average (g b c ∘ σ) ≤ average (g b c) - δ)
  let E₃ (σ : Fin t → V) : Prop := ∃ d, ∃ j, H d (σ j)
  have hcover (σ : Fin t → V) :
      ¬ ConditionalSampleGood f g H δ η σ → (E₁ σ ∨ E₂ σ) ∨ E₃ σ := by
    intro hbad
    by_cases h₁ : E₁ σ
    · exact Or.inl (Or.inl h₁)
    by_cases h₂ : E₂ σ
    · exact Or.inl (Or.inr h₂)
    apply Or.inr
    by_contra h₃
    apply hbad
    refine ⟨?_, ?_, ?_⟩
    · intro a
      exact lt_of_not_ge (fun h => h₁ ⟨a, h⟩)
    · intro b
      exact lt_of_not_ge (fun h => h₂ ⟨b, h⟩)
    · intro d j h
      exact h₃ ⟨d, j, h⟩
  have h₁ : finiteProb E₁ ≤ (Fintype.card A : ℝ) * Real.exp (-2 * δ ^ 2 * t) :=
    bad_sample_fraction_le f hf ht hδ
  have h₂ : finiteProb E₂ ≤
      (Fintype.card B : ℝ) * (Real.exp (-2 * δ ^ 2 * t) / η) := by
    calc
      _ ≤ ∑ b : B, finiteProb (fun σ : Fin t → V =>
          η ≤ finiteProb (fun c => average (g b c ∘ σ) ≤ average (g b c) - δ)) :=
        finiteProb_exists_le _
      _ ≤ ∑ _b : B, Real.exp (-2 * δ ^ 2 * t) / η :=
        Finset.sum_le_sum (fun b _ => bad_color_fraction_tail_le (g b) (hg b) ht hδ hη)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h₃ : finiteProb E₃ ≤ (Fintype.card D : ℝ) * t * β := by
    calc
      _ ≤ ∑ d : D, finiteProb (fun σ : Fin t → V => ∃ j, H d (σ j)) :=
        finiteProb_exists_le _
      _ ≤ ∑ _d : D, (t : ℝ) * β := by
        apply Finset.sum_le_sum
        intro d _
        exact (finiteProb_sample_hits_le (H d)).trans
          (mul_le_mul_of_nonneg_left (hH d) (Nat.cast_nonneg t))
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
  have hor := (finiteProb_mono hcover).trans
    ((finiteProb_or_le (fun σ => E₁ σ ∨ E₂ σ) E₃).trans
      (add_le_add (finiteProb_or_le E₁ E₂) (le_refl _)))
  exact hor.trans (add_le_add (add_le_add h₁ h₂) h₃)

/-- The three actual failure estimates imply the cardinality budget used
by the simultaneous bad-set avoidance theorem. -/
theorem conditionalSampleGood_bad_card_le
    (f : A → V → ℝ) (g : ∀ b, C b → V → ℝ) (H : D → V → Prop)
    (hf : ∀ a v, f a v ∈ Set.Icc (0 : ℝ) 1)
    (hg : ∀ b c v, g b c v ∈ Set.Icc (0 : ℝ) 1)
    (ht : 0 < t) {δ η β : ℝ} (hδ : 0 ≤ δ) (hη : 0 < η)
    (hH : ∀ d, finiteProb (H d) ≤ β)
    (hbudget : (Fintype.card A : ℝ) * Real.exp (-2 * δ ^ 2 * t) +
      (Fintype.card B : ℝ) * (Real.exp (-2 * δ ^ 2 * t) / η) +
      (Fintype.card D : ℝ) * t * β ≤ 1 / 9) :
    9 * (Finset.univ.filter (fun σ : Fin t → V =>
      ¬ ConditionalSampleGood f g H δ η σ)).card ≤ Fintype.card (Fin t → V) := by
  have hp := (conditionalSampleGood_failure_le f g H hf hg ht hδ hη hH).trans hbudget
  have hn : (0 : ℝ) < Fintype.card (Fin t → V) := Nat.cast_pos.mpr Fintype.card_pos
  have h := (div_le_iff₀ hn).mp hp
  change ((Finset.univ.filter (fun σ : Fin t → V =>
    ¬ ConditionalSampleGood f g H δ η σ)).card : ℝ) ≤ _ at h
  have h' : (9 : ℝ) * (Finset.univ.filter (fun σ : Fin t → V =>
      ¬ ConditionalSampleGood f g H δ η σ)).card ≤ Fintype.card (Fin t → V) := by
    linarith only [h]
  exact_mod_cast h'

end SingletonTransfer.Reduced.Sampling
