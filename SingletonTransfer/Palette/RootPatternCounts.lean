module

public import SingletonTransfer.Palette.RootLabellingPullback
public import SingletonTransfer.Palette.Clone
public import SingletonTransfer.Weighted.IndependentMarginals

/-! Actual labelled homomorphism events and bounded injective invalid images. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Palette

open WeightedKernel
open scoped BigOperators

universe u v w z
attribute [local instance] Classical.propDecidable

variable {k q H : ℕ} {I : Type u} [Fintype I] {V : Type v} [Fintype V]
  {L : Type w}

/-- All actual tuple-preserving maps whose labels agree at every source colour. -/
def labelledHomCopies (P : Palette k I) (ℓ : I → L) (Q : Palette k V)
    (ρ : V → L) : Finset (I → V) :=
  Finset.univ.filter fun f =>
    (∀ t ∈ P.tuples, f ∘ t ∈ Q.tuples) ∧ ∀ i, ρ (f i) = ℓ i

@[simp] theorem mem_labelledHomCopies (P : Palette k I) (ℓ : I → L)
    (Q : Palette k V) (ρ : V → L) (f : I → V) :
    f ∈ labelledHomCopies P ℓ Q ρ ↔
      (∀ t ∈ P.tuples, f ∘ t ∈ Q.tuples) ∧ ∀ i, ρ (f i) = ℓ i := by
  simp only [labelledHomCopies, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Independent weighted probability of a genuine labelled homomorphism. -/
def labelledHomDensity (P : Palette k I) (ℓ : I → L) (Q : Palette k V)
    (ρ : V → L) (μ : V → ℝ) : ℝ :=
  mass (piWeight (fun _ : I => μ)) (labelledHomCopies P ℓ Q ρ)

variable {ι : Type w} {W : ι → Type z}

/-- Injective ordered images whose actual induced palette has invalid labels. -/
def rootInvalidTuples (A : ∀ i, Palette 3 (W i)) (Q : Palette 3 V)
    (ρ : V → Option (Fin q)) (r : ℕ) : Finset (Fin r → V) :=
  Finset.univ.filter fun g => Function.Injective g ∧
    ¬ ValidRootLabelling A (Q.clone g) (ρ ∘ g)

@[simp] theorem mem_rootInvalidTuples (A : ∀ i, Palette 3 (W i)) (Q : Palette 3 V)
    (ρ : V → Option (Fin q)) (r : ℕ) (g : Fin r → V) :
    g ∈ rootInvalidTuples A Q ρ r ↔ Function.Injective g ∧
      ¬ ValidRootLabelling A (Q.clone g) (ρ ∘ g) := by
  simp only [rootInvalidTuples, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Total probability of bounded injective invalid labelled images. -/
def rootInvalidMass (A : ∀ i, Palette 3 (W i)) (Q : Palette 3 V)
    (ρ : V → Option (Fin q)) (μ : V → ℝ) (H : ℕ) : ℝ :=
  ∑ r : Fin (H+1), mass (piWeight (fun _ : Fin r.val => μ))
    (rootInvalidTuples A Q ρ r.val)

end SingletonTransfer.Palette
