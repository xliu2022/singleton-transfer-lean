module

public import SingletonTransfer.Weighted.ChannelSourceEmbedding

/-! # Extending a channel along an actual target embedding -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.WeightedChannel

open WeightedKernel

universe u v w

variable {U : Type u} {Y : Type v} {X : Type w}

def targetEmbeddingKernel (e : U ↪ Y) (K : U → X → ℝ) (y : Y) (x : X) : ℝ :=
  sourceEmbeddingKernel e (fun x u => K u x) x y

theorem targetEmbeddingKernel_apply (e : U ↪ Y) (K : U → X → ℝ) (u : U) (x : X) :
    targetEmbeddingKernel e K (e u) x = K u x :=
  sourceEmbeddingKernel_apply e (fun x u => K u x) x u

theorem targetEmbeddingKernel_nonneg (e : U ↪ Y) {K : U → X → ℝ}
    (hK : ∀ u x, 0 ≤ K u x) (y : Y) (x : X) : 0 ≤ targetEmbeddingKernel e K y x :=
  sourceEmbeddingKernel_nonneg e (fun x u => hK u x) x y

variable [Fintype U] [Fintype X] [Fintype Y]

theorem Stationary.targetEmbedding {μ : X → ℝ} {ν : U → ℝ} {K : U → X → ℝ}
    (hK : Stationary μ ν K) (hμ : Palette.IsProbabilityWeight μ) (e : U ↪ Y) :
    Stationary μ (Palette.pushWeight e ν) (targetEmbeddingKernel e K) := by
  have ht : Stationary ν μ (fun x u => K u x) := ⟨hK.2, hK.1⟩
  have he := ht.sourceEmbedding hμ e
  exact ⟨he.2, he.1⟩

theorem MeanZeroBound.targetEmbedding {μ : X → ℝ} {ν : U → ℝ}
    {K : U → X → ℝ} {ρ : ℝ} (hK : MeanZeroBound μ ν K ρ) (e : U ↪ Y) :
    MeanZeroBound μ (Palette.pushWeight e ν) (targetEmbeddingKernel e K) ρ := by
  intro f hf
  rw [normSq_pushWeight]
  have he : (apply μ (targetEmbeddingKernel e K) f) ∘ e = apply μ K f := by
    funext u
    simp only [Function.comp_apply, apply, targetEmbeddingKernel_apply]
  rw [he]
  exact hK f hf

end SingletonTransfer.WeightedChannel
