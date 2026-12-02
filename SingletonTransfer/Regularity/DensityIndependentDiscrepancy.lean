module

public import SingletonTransfer.Regularity.UnionAmplification
public import SingletonTransfer.Regularity.AmplificationParameters

/-!
# Density-independent top tolerance from union amplification

An overlap second-moment bound lets the number of union tests absorb an
arbitrarily small later density. The tolerance is chosen first. The overlap
bound is explicit; its verification for doubled lower complexes is separate.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

open Reduced.Sampling

universe u v

section Scaled

variable {X : Type u} [Fintype X] [DecidableEq X]
  {B : Type v} [Fintype B] [Nonempty B]

/-- A second-moment overlap estimate gives the density-scaled discrepancy
whenever the scalar test-count budget holds. -/
theorem DiscrepancyOn.average_discrepancy_le_density_scaled
    {E Ω : Finset X} {test : Finset X → Prop} {q : ℕ} {d δ ε μ : ℝ}
    (h : DiscrepancyOn E Ω (IsTestUnion test q) d δ) (hq : 0 < q)
    (hd : d ∈ Set.Icc (0 : ℝ) 1) (A : B → Finset X)
    (hA : ∀ b, test (A b)) (hAΩ : ∀ b, A b ⊆ Ω)
    (hoverlap : average (fun b => average (fun c => ((A b ∩ A c).card : ℝ))) ≤
      2 * μ ^ 2 * (Ω.card : ℝ))
    (hbudget : δ / (q : ℝ) + ((q : ℝ) - 1) * μ ^ 2 ≤ ε * μ) :
    |average (fun b => discrepancy E (A b) d)| ≤ ε * μ * (Ω.card : ℝ) := by
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hfactor : 0 ≤ ((q : ℝ) - 1) / 2 := div_nonneg (by linarith) (by norm_num)
  calc
    _ ≤ δ * (Ω.card : ℝ) / (q : ℝ) + ((q : ℝ) - 1) / 2 *
        average (fun b => average (fun c => ((A b ∩ A c).card : ℝ))) :=
      h.average_discrepancy_le_union_overlap hq hd A hA hAΩ
    _ ≤ δ * (Ω.card : ℝ) / (q : ℝ) +
        ((q : ℝ) - 1) / 2 * (2 * μ ^ 2 * (Ω.card : ℝ)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hoverlap hfactor)
    _ = (δ / (q : ℝ) + ((q : ℝ) - 1) * μ ^ 2) * (Ω.card : ℝ) := by ring
    _ ≤ ε * μ * (Ω.card : ℝ) :=
      mul_le_mul_of_nonneg_right hbudget (Nat.cast_nonneg _)

end Scaled

/-- The top error precedes every positive lower density; the test count
then precedes every actual finite family satisfying the overlap estimate. -/
theorem exists_density_independent_union_tolerance {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ μ : ℝ, 0 < μ →
      ∃ q : ℕ, 0 < q ∧
        ∀ (X : Type u) [Fintype X] [DecidableEq X]
          (B : Type v) [Fintype B] [Nonempty B]
          (E Ω : Finset X) (test : Finset X → Prop) (d : ℝ)
          (A : B → Finset X),
          d ∈ Set.Icc (0 : ℝ) 1 →
          (∀ b, test (A b)) → (∀ b, A b ⊆ Ω) →
          average (fun b => average (fun c => ((A b ∩ A c).card : ℝ))) ≤
            2 * μ ^ 2 * (Ω.card : ℝ) →
          DiscrepancyOn E Ω (IsTestUnion test q) d δ →
          |average (fun b => discrepancy E (A b) d)| ≤ ε * μ * (Ω.card : ℝ) := by
  obtain ⟨δ, hδ, h⟩ := exists_top_tolerance_for_union_amplification hε
  refine ⟨δ, hδ, fun μ hμ => ?_⟩
  obtain ⟨q, hq, hbudget⟩ := h μ hμ
  refine ⟨q, hq, ?_⟩
  intro X _ _ B _ _ E Ω test d A hd hA hAΩ hoverlap hdisc
  exact hdisc.average_discrepancy_le_density_scaled hq hd A hA hAΩ hoverlap hbudget

/-- The same parameter order starts from relative top regularity, including
small individual tests via its absolute discrepancy consequence. -/
theorem exists_density_independent_union_regularity_tolerance {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ μ : ℝ, 0 < μ →
      ∃ q : ℕ, 0 < q ∧
        ∀ (X : Type u) [Fintype X] [DecidableEq X]
          (B : Type v) [Fintype B] [Nonempty B]
          (E Ω : Finset X) (test : Finset X → Prop) (d : ℝ)
          (A : B → Finset X),
          d ∈ Set.Icc (0 : ℝ) 1 →
          (∀ b, test (A b)) → (∀ b, A b ⊆ Ω) →
          average (fun b => average (fun c => ((A b ∩ A c).card : ℝ))) ≤
            2 * μ ^ 2 * (Ω.card : ℝ) →
          RegularOn E Ω (IsTestUnion test q) d δ →
          |average (fun b => discrepancy E (A b) d)| ≤ ε * μ * (Ω.card : ℝ) := by
  obtain ⟨δ, hδ, h⟩ := exists_density_independent_union_tolerance.{u, v} hε
  refine ⟨δ, hδ, fun μ hμ => ?_⟩
  obtain ⟨q, hq, hqspec⟩ := h μ hμ
  refine ⟨q, hq, ?_⟩
  intro X _ _ B _ _ E Ω test d A hd hA hAΩ hoverlap hreg
  exact hqspec X B E Ω test d A hd hA hAΩ hoverlap (hreg.discrepancyOn hd hδ.le)

end SingletonTransfer.Regularity
