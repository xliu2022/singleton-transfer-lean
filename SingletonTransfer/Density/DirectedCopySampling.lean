module

public import SingletonTransfer.Palette.CopyCounts
public import SingletonTransfer.Palette.CompletionSampling
public import SingletonTransfer.Density.SamplingPrefixMass

/-! Double counting actual copies in injective random directed samples. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Palette

open SamplingProbability
open scoped BigOperators

universe u v w
attribute [local instance] Classical.propDecidable
variable {ι : Type u} [Fintype ι] {C : ι → Type v} [∀ i, Fintype (C i)]
  {V : Type w} [Fintype V] [Nonempty V]

theorem finiteProb_sample_contains_le (F : ∀ i, Palette 3 (C i))
    (P : Palette 3 V) (m : ℕ) {δ : ℝ}
    (hcount : ∀ i, ((embeddingFunctions (F i) P).card : ℝ) ≤
      δ*(Fintype.card V : ℝ)^Fintype.card (C i)) :
    finiteProb (fun f : Fin m → V => Function.Injective f ∧
      ¬ FreeFamily F (sampledRainbow P f)) ≤
      (Fintype.card (Σ i, C i ↪ Fin m) : ℝ)*δ := by
  classical
  let E : (Σ i, C i ↪ Fin m) → (Fin m → V) → Prop := fun j f =>
    (f ∘ j.2) ∈ embeddingFunctions (F j.1) P
  have hprob (j : Σ i, C i ↪ Fin m) : finiteProb (E j) =
      ((embeddingFunctions (F j.1) P).card : ℝ)/(Fintype.card V : ℝ)^Fintype.card (C j.1) := by
    calc
      _ = finiteProb (fun g => g ∈ embeddingFunctions (F j.1) P) := by
        convert finiteProb_restrict_injective j.2
          (fun g => g ∈ embeddingFunctions (F j.1) P) using 1
        exact finiteProb_instances _ _ _ _ _
      _ = _ := finiteProb_embeddingFunctions (F j.1) P
  have hbound (j : Σ i, C i ↪ Fin m) : finiteProb (E j) ≤ δ := by
    rw [hprob]
    exact (div_le_iff₀ (pow_pos (Nat.cast_pos.mpr Fintype.card_pos) _)).mpr (hcount j.1)
  have hsubset : finiteProb (fun f : Fin m → V => Function.Injective f ∧
      ¬ FreeFamily F (sampledRainbow P f)) ≤ finiteProb (fun f => ∃ j, E j f) := by
    apply finiteProb_mono
    rintro f ⟨hf,hfree⟩
    change ¬ ∀ i, ¬ Nonempty (Embedding (F i) (sampledRainbow P f)) at hfree
    push Not at hfree
    obtain ⟨i,⟨e⟩⟩ := hfree
    refine ⟨⟨i,⟨e,e.injective⟩⟩,?_⟩
    exact ((sampledRainbowEmbedding P ⟨f,hf⟩).comp e).mem_embeddingFunctions
  calc
    _ ≤ finiteProb (fun f => ∃ j, E j f) := hsubset
    _ ≤ ∑ j, finiteProb (E j) := finiteProb_exists_le E
    _ ≤ ∑ _j : Σ i, C i ↪ Fin m, δ := Finset.sum_le_sum fun j _ => hbound j
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

end SingletonTransfer.Palette
