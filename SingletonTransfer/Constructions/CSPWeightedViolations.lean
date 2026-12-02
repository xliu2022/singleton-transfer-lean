module

public import SingletonTransfer.Constructions.CSPClone
public import SingletonTransfer.Regularity.UnaryRepresentativeEvents
public import SingletonTransfer.Weighted.NonStrictMeanSelection
public import Mathlib.Topology.Algebra.Polynomial

/-!
# Weighted actual constraint violations and exact clone-label pullback

Independent representatives of original variable fibres pull a clone
labelling back to one genuine labelling of the original variables. The
expected weighted violation count is exactly the normalized actual count
in the uniform clone, because every original clause uses distinct variables.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.FiniteCSP

open scoped BigOperators
open Regularity Regularity.UnaryPartition WeightedKernel Reduced.Sampling

universe u v
attribute [local instance] Classical.propDecidable

variable {k h : ℕ} {V : Type u} [Fintype V] {L : Type v} [Fintype L]

namespace System

/-- Probability that the specified labels match one forbidden tuple. -/
def labelMatch (ℓ : Fin k → L) (σ : V → L) (x : Fin k → V) : ℝ :=
  if ∀ i, σ (x i) = ℓ i then 1 else 0

/-- Sum of actual weighted violated-clause probabilities. -/
def weightedViolations (C : System k V L) (μ : V → ℝ) (σ : V → L) : ℝ :=
  ∑ ℓ, mass (piWeight (fun _ : Fin k => μ)) (C.violated σ ℓ)

omit [Fintype V] in
theorem weightedViolations_nonneg (C : System k V L) {μ : V → ℝ}
    (hμ : ∀ v, 0 ≤ μ v) (σ : V → L) : 0 ≤ C.weightedViolations μ σ :=
  Finset.sum_nonneg fun _ _ => mass_nonneg
    (fun x => Finset.prod_nonneg fun i _ => hμ (x i)) _

omit [Fintype V] in
/-- Exact finite expansion over the original actual relations. -/
theorem weightedViolations_eq_sum (C : System k V L) (μ : V → ℝ) (σ : V → L) :
    C.weightedViolations μ σ =
      ∑ ℓ, ∑ x ∈ C.relations ℓ, (∏ i, μ (x i)) * labelMatch ℓ σ x := by
  unfold weightedViolations
  apply Finset.sum_congr rfl
  intro ℓ _
  rw [violated, mass, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : ∀ i, σ (x i) = ℓ i <;>
    simp only [hx, labelMatch, implies_true, ite_true, ite_false, mul_one, mul_zero, piWeight]

/-- Uniform weights give exactly the usual normalized actual clause count. -/
theorem weightedViolations_uniform (C : System k V L) (σ : V → L) :
    C.weightedViolations (uniformWeight V) σ =
      (C.violationCount σ : ℝ) / (Fintype.card V : ℝ)^k := by
  simp only [weightedViolations, pi_uniformWeight, mass_uniform,
    Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
    violationCount, Nat.cast_sum, Finset.sum_div]

omit [Fintype V] in
/-- Every fixed labelling has a polynomial weighted violation count. -/
theorem continuous_weightedViolations (C : System k V L) (σ : V → L) :
    Continuous (fun μ => C.weightedViolations μ σ) := by
  unfold weightedViolations mass piWeight
  fun_prop

end System

namespace MixedSystem

/-- One actual weighted error, summed over all arities. -/
def weightedViolations (C : MixedSystem h V L) (μ : V → ℝ) (σ : V → L) : ℝ :=
  ∑ r, (C r).weightedViolations μ σ

theorem weightedViolations_uniform (C : MixedSystem h V L) (σ : V → L) :
    C.weightedViolations (uniformWeight V) σ = C.violationDensity σ := by
  simp only [weightedViolations, System.weightedViolations_uniform, violationDensity]

omit [Fintype V] in
theorem continuous_weightedViolations (C : MixedSystem h V L) (σ : V → L) :
    Continuous (fun μ => C.weightedViolations μ σ) := by
  exact continuous_finsetSum _ (fun r _ => System.continuous_weightedViolations (C r) σ)

/-- A finite union of closed label-assignment choices. -/
theorem isClosed_exists_weightedViolations_le (C : MixedSystem h V L) (a : ℝ) :
    IsClosed {μ : V → ℝ | ∃ σ : V → L, C.weightedViolations μ σ ≤ a} := by
  simp only [Set.ofPred_exists]
  exact isClosed_iUnion_of_finite fun σ => isClosed_le
    (continuous_weightedViolations C σ) continuous_const

end MixedSystem

section Representatives

variable [Nonempty V]

/-- Pulling a clone labelling back by independent fibre representatives has
exactly the original normalized clone error in expectation. -/
theorem mean_weightedViolations_representatives (P : UnaryPartition V)
    (C : System k (Fin P.size) L) (τ : V → L) :
    mean (piWeight P.representativeWeight)
      (fun σ => C.weightedViolations P.labelMass (τ ∘ σ)) =
      (C.clone P.label).weightedViolations (uniformWeight V) τ := by
  simp only [System.weightedViolations_eq_sum]
  rw [mean_sum]
  apply Finset.sum_congr rfl
  intro ℓ _
  have hleft : mean (piWeight P.representativeWeight)
      (fun σ => ∑ x ∈ C.relations ℓ,
        (∏ i, P.labelMass (x i)) * System.labelMatch ℓ (τ ∘ σ) x) =
      mean (uniformWeight (Fin k → V))
        (fun x => if P.profile (Fin k) x ∈ C.relations ℓ then System.labelMatch ℓ τ x else 0) := by
    have h := P.mean_representative_relation (C.relations ℓ) (C.injective ℓ)
      (System.labelMatch ℓ τ)
    exact h
  rw [hleft]
  unfold mean
  rw [System.clone, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  have hw : uniformWeight (Fin k → V) x = ∏ i, uniformWeight V (x i) :=
    (congrFun (pi_uniformWeight (X := fun _ : Fin k => V)) x).symm
  rw [hw]
  change (∏ i, uniformWeight V (x i)) *
      (if P.profile (Fin k) x ∈ C.relations ℓ then System.labelMatch ℓ τ x else 0) =
    if P.profile (Fin k) x ∈ C.relations ℓ then
      (∏ i, uniformWeight V (x i)) * System.labelMatch ℓ τ x else 0
  by_cases hx : P.profile (Fin k) x ∈ C.relations ℓ <;>
    simp only [hx, ite_true, ite_false, mul_zero]

/-- The same representative choice handles all arities together. -/
theorem mean_mixed_weightedViolations_representatives (P : UnaryPartition V)
    (C : MixedSystem h (Fin P.size) L) (τ : V → L) :
    mean (piWeight P.representativeWeight)
      (fun σ => C.weightedViolations P.labelMass (τ ∘ σ)) =
      (C.clone P.label).weightedViolations (uniformWeight V) τ := by
  change mean (piWeight P.representativeWeight)
    (fun σ => ∑ r, (C r).weightedViolations P.labelMass (τ ∘ σ)) = _
  rw [mean_sum]
  exact Finset.sum_congr rfl fun r _ => mean_weightedViolations_representatives P (C r) τ

/-- One actual base labelling has at most the total uniform clone error. -/
theorem exists_mixed_labelling_of_clone (P : UnaryPartition V)
    (C : MixedSystem h (Fin P.size) L) (τ : V → L) {a : ℝ}
    (ha : (C.clone P.label).weightedViolations (uniformWeight V) τ ≤ a) :
    ∃ σ : Fin P.size → L, C.weightedViolations P.labelMass σ ≤ a := by
  have hm := (mean_mixed_weightedViolations_representatives P C τ).trans_le ha
  obtain ⟨σ, _hσ, hs⟩ := exists_pos_weight_of_mean_le
    (isProbabilityWeight_pi P.isProbabilityWeight_representativeWeight) hm
  exact ⟨τ ∘ σ, hs⟩

end Representatives
end SingletonTransfer.FiniteCSP
