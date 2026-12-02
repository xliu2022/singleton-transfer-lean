module

public import SingletonTransfer.Palette.Embeddings
public import SingletonTransfer.Weighted.IndependentMarginals
public import SingletonTransfer.Density.SamplingInjection

/-! Actual position-preserving homomorphisms and embeddings, retaining every source vertex. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Palette

open WeightedKernel
open scoped BigOperators

universe u v
attribute [local instance] Classical.propDecidable
variable {k : ℕ} {V : Type u} {W : Type v} [Fintype V] [Fintype W]

def homFunctions (P : Palette k V) (Q : Palette k W) : Finset (V → W) :=
  Finset.univ.filter fun f => ∀ t ∈ P.tuples, f ∘ t ∈ Q.tuples

@[simp] theorem mem_homFunctions {P : Palette k V} {Q : Palette k W} {f : V → W} :
    f ∈ homFunctions P Q ↔ ∀ t ∈ P.tuples, f ∘ t ∈ Q.tuples := by
  simp only [homFunctions,Finset.mem_filter,Finset.mem_univ,true_and]

def embeddingFunctions (P : Palette k V) (Q : Palette k W) : Finset (V → W) :=
  Finset.univ.filter fun f => Function.Injective f ∧ f ∈ homFunctions P Q

@[simp] theorem mem_embeddingFunctions {P : Palette k V} {Q : Palette k W} {f : V → W} :
    f ∈ embeddingFunctions P Q ↔ Function.Injective f ∧
      ∀ t ∈ P.tuples, f ∘ t ∈ Q.tuples := by
  simp only [embeddingFunctions,Finset.mem_filter,Finset.mem_univ,true_and,mem_homFunctions]

def embeddingOfMem {P : Palette k V} {Q : Palette k W} {f : V → W}
    (hf : f ∈ embeddingFunctions P Q) : Embedding P Q :=
  ⟨f,(mem_embeddingFunctions.mp hf).1,(mem_embeddingFunctions.mp hf).2⟩

theorem Embedding.mem_embeddingFunctions {P : Palette k V} {Q : Palette k W}
    (f : Embedding P Q) : (fun x => f x) ∈ embeddingFunctions P Q :=
  Palette.mem_embeddingFunctions.mpr ⟨f.injective,f.map_tuple⟩

theorem embeddingFunctions_nonempty_iff (P : Palette k V) (Q : Palette k W) :
    (embeddingFunctions P Q).Nonempty ↔ Nonempty (Embedding P Q) := by
  constructor
  · rintro ⟨f,hf⟩
    exact ⟨embeddingOfMem hf⟩
  · rintro ⟨f⟩
    exact ⟨f,f.mem_embeddingFunctions⟩

def homDensity (P : Palette k V) (Q : Palette k W) (μ : W → ℝ) : ℝ :=
  mass (piWeight (fun _ : V => μ)) (homFunctions P Q)

theorem homDensity_eq_mean (P : Palette k V) (Q : Palette k W) (μ : W → ℝ) :
    homDensity P Q μ = mean (piWeight (fun _ : V => μ)) (indicator (homFunctions P Q)) :=
  (mean_indicator _ _).symm

theorem finiteProb_embeddingFunctions (P : Palette k V) (Q : Palette k W) :
    SamplingProbability.finiteProb (fun f => f ∈ embeddingFunctions P Q) =
      ((embeddingFunctions P Q).card : ℝ)/(Fintype.card W : ℝ)^Fintype.card V := by
  have he : Finset.univ.filter (fun f => f ∈ embeddingFunctions P Q) =
      embeddingFunctions P Q := by ext f; simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  simp only [SamplingProbability.finiteProb,he,Fintype.card_fun,Nat.cast_pow]

end SingletonTransfer.Palette
