module

public import SingletonTransfer.Weighted.RectangularKernel
public import SingletonTransfer.Weighted.AlignedSampling

/-!
# Extending a finite channel along an actual source embedding

The source probability is pushed forward. At points outside its support
the kernel is set to one, preserving both stationary identities, while
all means and centered norm bounds remain exactly unchanged.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.WeightedChannel

open WeightedKernel
open scoped BigOperators

universe u v w

attribute [local instance] Classical.propDecidable

variable {U : Type u} {X : Type v} {Y : Type w}

def sourceEmbeddingKernel (e : U ↪ X) (K : Y → U → ℝ) (y : Y) (x : X) : ℝ :=
  if h : ∃ u, e u = x then K y h.choose else 1

theorem sourceEmbeddingKernel_apply (e : U ↪ X) (K : Y → U → ℝ) (y : Y) (u : U) :
    sourceEmbeddingKernel e K y (e u) = K y u := by
  classical
  have h : ∃ v, e v = e u := ⟨u, rfl⟩
  rw [sourceEmbeddingKernel, dite_eq_left h]
  rw [e.injective h.choose_spec]

theorem sourceEmbeddingKernel_nonneg (e : U ↪ X) {K : Y → U → ℝ}
    (hK : ∀ y u, 0 ≤ K y u) (y : Y) (x : X) : 0 ≤ sourceEmbeddingKernel e K y x := by
  unfold sourceEmbeddingKernel
  split_ifs
  · exact hK _ _
  · norm_num

variable [Fintype U] [Fintype X] [Fintype Y]

omit [Fintype Y] in
theorem normSq_pushWeight (e : U → X) (μ : U → ℝ) (f : X → ℝ) :
    normSq (Palette.pushWeight e μ) f = normSq μ (f ∘ e) :=
  mean_pushWeight e μ (fun x => (f x) ^ 2)

omit [Fintype Y] in
theorem apply_sourceEmbeddingKernel (e : U ↪ X) (μ : U → ℝ)
    (K : Y → U → ℝ) (f : X → ℝ) (y : Y) :
    apply (Palette.pushWeight e μ) (sourceEmbeddingKernel e K) f y =
      apply μ K (f ∘ e) y := by
  have hform : apply (Palette.pushWeight e μ) (sourceEmbeddingKernel e K) f y =
      mean (Palette.pushWeight e μ) (fun x => sourceEmbeddingKernel e K y x * f x) := by
    simp only [apply, mean, mul_assoc]
  rw [hform, mean_pushWeight]
  simp only [mean, apply, Function.comp_apply, sourceEmbeddingKernel_apply, mul_assoc]

theorem Stationary.sourceEmbedding {μ : U → ℝ} {ν : Y → ℝ} {K : Y → U → ℝ}
    (hK : Stationary μ ν K) (hν : Palette.IsProbabilityWeight ν) (e : U ↪ X) :
    Stationary (Palette.pushWeight e μ) ν (sourceEmbeddingKernel e K) := by
  constructor
  · intro y
    calc
      _ = apply (Palette.pushWeight e μ) (sourceEmbeddingKernel e K) (fun _ => 1) y := by
        simp only [apply, mul_one, rowMass]
      _ = apply μ K (fun _ => 1) y := apply_sourceEmbeddingKernel e μ K (fun _ => 1) y
      _ = 1 := by simpa only [apply, mul_one, rowMass] using hK.1 y
  · intro x
    by_cases hx : ∃ u, e u = x
    · obtain ⟨u, rfl⟩ := hx
      simpa only [columnMass, sourceEmbeddingKernel_apply] using hK.2 u
    · simpa only [columnMass, sourceEmbeddingKernel, hx, dite_false, mul_one] using hν.2

theorem MeanZeroBound.sourceEmbedding {μ : U → ℝ} {ν : Y → ℝ} {K : Y → U → ℝ} {ρ : ℝ}
    (hK : MeanZeroBound μ ν K ρ) (e : U ↪ X) :
    MeanZeroBound (Palette.pushWeight e μ) ν (sourceEmbeddingKernel e K) ρ := by
  intro f hf
  have hf' : mean μ (f ∘ e) = 0 := (mean_pushWeight e μ f).symm.trans hf
  have hop : apply (Palette.pushWeight e μ) (sourceEmbeddingKernel e K) f = apply μ K (f ∘ e) :=
    funext (apply_sourceEmbeddingKernel e μ K f)
  rw [hop, normSq_pushWeight]
  exact hK _ hf'

theorem stationary_constant {μ : X → ℝ} {ν : Y → ℝ}
    (hμ : Palette.IsProbabilityWeight μ) (hν : Palette.IsProbabilityWeight ν) :
    Stationary μ ν (fun _ _ => 1) := by
  constructor
  · intro y; simpa only [rowMass, mul_one] using hμ.2
  · intro x; simpa only [columnMass, mul_one] using hν.2

theorem meanZeroBound_constant (μ : X → ℝ) (ν : Y → ℝ) (hμ : ∀ x, 0 ≤ μ x) (ρ : ℝ) :
    MeanZeroBound μ ν (fun _ _ => 1) ρ := by
  intro f hf
  have hop : apply μ (fun (_ : Y) (_ : X) => 1) f = fun _ => 0 := by
    funext y
    simpa only [apply, mul_one, mean] using hf
  rw [hop]
  simpa only [normSq, zero_pow (by decide : 2 ≠ 0), mul_zero, Finset.sum_const_zero] using
    mul_nonneg (sq_nonneg ρ) (normSq_nonneg hμ f)

end SingletonTransfer.WeightedChannel
