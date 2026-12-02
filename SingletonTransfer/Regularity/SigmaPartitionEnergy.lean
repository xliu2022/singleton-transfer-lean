module

public import SingletonTransfer.Regularity.PartitionEnergyTransport

/-!
# Energy on genuinely disjoint constituent domains

Retaining the constituent index in a partition label separates its actual
conditional averages. The total weighted energy therefore equals the sum
of the constituent energies, even when their label types differ. For equal
constituent cardinalities and constant original-host weight this gives the
exact conversion to a sum of uniformly normalized constituent energies.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

open scoped BigOperators
open WeightedKernel Reduced.Sampling

universe u v w z

attribute [local instance] Classical.propDecidable

variable {I : Type u} {X : I → Type v} {A : I → Type w}

/-- The constituent is part of the label, so distinct constituents cannot
be mixed by a conditional average. -/
def sigmaPartition (p : ∀ i, X i → A i) (x : Sigma X) : Sigma A :=
  ⟨x.1, p x.1 x.2⟩

@[simp] theorem sigmaPartition_apply (p : ∀ i, X i → A i) (i : I) (x : X i) :
    sigmaPartition p ⟨i, x⟩ = ⟨i, p i x⟩ := rfl

variable [Fintype I] [∀ i, Fintype (X i)]

/-- A labelled cell reads only its actual constituent's weights. -/
theorem pushWeight_sigmaPartition (p : ∀ i, X i → A i) (μ : Sigma X → ℝ)
    (i : I) (a : A i) :
    Palette.pushWeight (sigmaPartition p) μ ⟨i, a⟩ =
      Palette.pushWeight (p i) (fun x => μ ⟨i, x⟩) a := by
  unfold Palette.pushWeight
  simp only [Finset.sum_filter, Fintype.sum_sigma, sigmaPartition_apply]
  rw [Finset.sum_eq_single i]
  · apply Finset.sum_congr rfl
    intro x _
    have heq : (⟨i, p i x⟩ : Sigma A) = ⟨i, a⟩ ↔ p i x = a :=
      ⟨fun h => sigma_mk_injective h, fun h => congrArg (Sigma.mk i) h⟩
    simp only [heq]
  · intro j _ hji
    apply Finset.sum_eq_zero
    intro x _
    have hne : (⟨j, p j x⟩ : Sigma A) ≠ ⟨i, a⟩ :=
      fun h => hji (congrArg Sigma.fst h)
    simp only [hne, ite_false]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

/-- Exact scalar-energy decomposition over the tagged actual domains. -/
theorem partitionEnergy_sigmaPartition (p : ∀ i, X i → A i)
    (μ f : Sigma X → ℝ) :
    partitionEnergy μ (sigmaPartition p) f =
      ∑ i, partitionEnergy (fun x => μ ⟨i, x⟩) (p i) (fun x => f ⟨i, x⟩) := by
  simp only [partitionEnergy, normSq, conditionalAverage, Fintype.sum_sigma,
    sigmaPartition_apply, cellAverage, cellTotal, cellMass, pushWeight_sigmaPartition]

variable {C : Type z} [Fintype C]

/-- All colours decompose using the same actual constituent partition. -/
theorem partitionColourEnergy_sigmaPartition (p : ∀ i, X i → A i)
    (μ : Sigma X → ℝ) (f : Sigma X → C) :
    partitionColourEnergy μ (sigmaPartition p) f =
      ∑ i, partitionColourEnergy (fun x => μ ⟨i, x⟩) (p i) (fun x => f ⟨i, x⟩) := by
  unfold partitionColourEnergy
  simp_rw [partitionEnergy_sigmaPartition]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro c _
  congr 1
  funext x
  simp only [indicator, mem_labelCell]

/-- Equal actual constituent sizes give the precise constant-weight
conversion. No positivity or nonemptiness hypotheses are needed. -/
theorem partitionColourEnergy_sigmaPartition_constant (p : ∀ i, X i → A i)
    (r : ℝ) (f : Sigma X → C) {n : ℕ} (hsize : ∀ i, Fintype.card (X i) = n) :
    partitionColourEnergy (fun _ => r) (sigmaPartition p) f =
      (r * n) * ∑ i, partitionColourEnergy (uniformWeight (X i)) (p i)
        (fun x => f ⟨i, x⟩) := by
  rw [partitionColourEnergy_sigmaPartition]
  simp only [partitionColourEnergy_constant_weight, hsize, Finset.mul_sum]

end SingletonTransfer.Regularity
