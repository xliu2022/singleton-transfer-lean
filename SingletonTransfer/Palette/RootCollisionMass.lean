module

public import SingletonTransfer.Palette.RootLabellingWeights
public import SingletonTransfer.Palette.CoordinateDeletion

/-!
# Exact collision loss for independent root-label classes

Completing all data tuples leaves only repeated root-label collisions.
Their exact ternary mass is three times the root-square sum minus twice
the root-cube sum. The estimate applies to arbitrary real weights and
actual no-repeat classes, with no optimality premise.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Palette

open scoped BigOperators
open WeightedKernel

universe u
variable {q : ℕ} {V : Type u} [Fintype V]

attribute [local instance] Classical.propDecidable

theorem conditionalDegree_complete_three (μ : V → ℝ) (s : Fin 3) (x : V) :
    conditionalDegree (complete 3 V) μ s x = (∑ y, μ y) ^ 2 := by
  rw [conditionalDegree_three_eq]
  simp only [complete, Finset.mem_univ, ite_true, ← Finset.mul_sum, ← Finset.sum_mul, pow_two]

theorem weightedValue_complete_rootExtension_three {w : V ⊕ Fin q → ℝ}
    (hw : IsProbabilityWeight w) :
    weightedValue ((complete 3 V).rootExtension q) w =
      1 - 3 * ∑ i : Fin q, w (Sum.inr i) ^ 2 + 2 * ∑ i : Fin q, w (Sum.inr i) ^ 3 := by
  have hdata (x : V) : conditionalDegree ((complete 3 V).rootExtension q) w 0 (Sum.inl x) =
      1 - ∑ i : Fin q, w (Sum.inr i) ^ 2 := by
    rw [conditionalDegree_rootExtension_data _ hw, conditionalDegree_complete_three]
    simp only [Function.comp_apply]
    ring
  have hroot (i : Fin q) :
      w (Sum.inr i) * conditionalDegree ((complete 3 V).rootExtension q) w 0 (Sum.inr i) =
        w (Sum.inr i) - 2 * w (Sum.inr i) ^ 2 + 2 * w (Sum.inr i) ^ 3 -
          w (Sum.inr i) * ∑ j : Fin q, w (Sum.inr j) ^ 2 := by
    rw [conditionalDegree_rootExtension_root _ hw]
    ring
  have htotal : (∑ x : V, w (Sum.inl x)) + (∑ i : Fin q, w (Sum.inr i)) = 1 := by
    simpa only [Fintype.sum_sum_type] using hw.2
  rw [← mean_conditionalDegree _ w (0 : Fin 3), mean, Fintype.sum_sum_type]
  simp_rw [hdata, hroot]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  have hmul := congrArg (fun x : ℝ => x * ∑ i : Fin q, w (Sum.inr i) ^ 2) htotal
  nlinarith only [htotal, hmul]

/-- Repeated selected root names account for an unavoidable exact loss. -/
theorem NoRepeatedRootLabels.weightedValue_le_cubic {P : Palette 3 V}
    (ρ : V → Option (Fin q)) (hρ : NoRepeatedRootLabels P ρ)
    {μ : V → ℝ} (hμ : IsProbabilityWeight μ) :
    P.weightedValue μ ≤ 1 - 3 * ∑ i, rootBlockMass μ ρ i ^ 2 +
      2 * ∑ i, rootBlockMass μ ρ i ^ 3 := by
  let D := rootDataColors ρ
  let T := (complete 3 D).rootExtension q
  let f : Hom P T := {
    toFun := rootLabellingMap ρ
    map_tuple := by
      intro t ht
      rcases mem_rootExtension.mp ((rootLabellingHom P ρ hρ).map_tuple t ht) with h | h
      · obtain ⟨s, _, hs⟩ := h
        exact mem_rootExtension.mpr (Or.inl ⟨s, Finset.mem_univ _, hs⟩)
      · exact mem_rootExtension.mpr (Or.inr h) }
  have h := f.weightedValue_le hμ.1
  rw [weightedValue_complete_rootExtension_three (hμ.pushWeight f)] at h
  have he (i : Fin q) : pushWeight f μ (Sum.inr i) = rootBlockMass μ ρ i :=
    pushWeight_rootLabellingMap_root ρ μ i
  simpa only [he] using h

end SingletonTransfer.Palette
