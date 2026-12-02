module

public import SingletonTransfer.Regularity.AmplifiedCountingStep

/-!
Kernel checks for the order of the density-independent tolerance choice
and for signed discrepancy averages. The overlap hypothesis remains explicit.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open SingletonTransfer SingletonTransfer.Regularity
open SingletonTransfer.Regularity.LocalVertices
open SingletonTransfer.Regularity.PartiteComplex
open SingletonTransfer.Reduced.Sampling

namespace Phase21CountingStepChecks

attribute [local instance] Classical.propDecidable

-- 1. The top tolerance precedes every positive density, and the test
-- count precedes both finite dimensions and all actual tested families.
example {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ μ : ℝ, 0 < μ → ∃ q : ℕ, 0 < q ∧
      ∀ n m : ℕ, ∀ E Ω : Finset (Fin n × Bool),
        ∀ test : Finset (Fin n × Bool) → Prop, ∀ d : ℝ,
          ∀ A : Fin (m + 1) → Finset (Fin n × Bool),
            d ∈ Set.Icc (0 : ℝ) 1 → (∀ b, test (A b)) →
            (∀ b, A b ⊆ Ω) →
            average (fun b => average (fun c => ((A b ∩ A c).card : ℝ))) ≤
              2 * μ ^ 2 * (Ω.card : ℝ) →
            RegularOn E Ω (IsTestUnion test q) d δ →
            |average (fun b => discrepancy E (A b) d)| ≤ ε * μ * (Ω.card : ℝ) := by
  obtain ⟨δ, hδ, h⟩ := exists_density_independent_union_regularity_tolerance hε
  refine ⟨δ, hδ, fun μ hμ => ?_⟩
  obtain ⟨q, hq, hqspec⟩ := h μ hμ
  refine ⟨q, hq, ?_⟩
  intro n m E Ω test d A hd hA hAΩ hoverlap hreg
  exact hqspec (Fin n × Bool) (Fin (m + 1)) E Ω test d A hd hA hAΩ hoverlap hreg

-- 2. Opposite fiber discrepancies cancel in the signed average. Their
-- mean absolute value remains positive and is a different quantity.
example : average (fun b : Fin 2 => discrepancy ({0} : Finset (Fin 2)) {b} (1 / 2)) = 0 ∧
    average (fun b : Fin 2 => |discrepancy ({0} : Finset (Fin 2)) {b} (1 / 2)|) = 1 / 2 := by
  norm_num [average, discrepancy, Fin.sum_univ_succ]

end Phase21CountingStepChecks
