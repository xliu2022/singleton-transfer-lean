module

public import SingletonTransfer.Regularity.DensityIndependentDiscrepancy
public import SingletonTransfer.Regularity.ComplexCountingStep
public import SingletonTransfer.Regularity.CliqueRegularityConversion

/-!
# An amplified actual top-face counting step

The residual constraints yield genuine one-test fibers. Union amplification
then bounds their signed counting discrepancy at the later density scale.
The required pair-overlap estimate is explicit, ready to be supplied by a
doubled lower-complex count.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.PartiteComplex

open scoped BigOperators
open LocalVertices Reduced.Sampling

universe u v

attribute [local instance] Classical.propDecidable

section Step

variable {I : Type u} [LinearOrder I] [Fintype I] {V : I → Type v}
  [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] {k q : ℕ}

/-- The overlap moment of actual outside fibers replaces an absolute
top error by an error proportional to the prescribed lower density. -/
theorem globalDomain_insert_discrepancy_le_of_overlap
    (R : ∀ Y : Finset I, Finset (LocalVertices V Y))
    (H : Finset (Finset I)) (e : Face k I) (hk : 0 < k)
    (hH : ∀ Y ∈ H, ¬ e.val ⊆ Y)
    (Ω : Finset (LocalVertices V e.val))
    (hΩ : ∀ b : LocalVertices V (Finset.univ \ e.val),
      fiber (globalDomain R H) e.val b ⊆ Ω)
    {d δ ε μ : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 1) (hq : 0 < q)
    (hreg : DiscrepancyOn (R e.val) Ω (FacePartition.FaceTest q e) d δ)
    (hoverlap : average (fun b : LocalVertices V (Finset.univ \ e.val) =>
      average (fun c : LocalVertices V (Finset.univ \ e.val) =>
        ((fiber (globalDomain R H) e.val b ∩
          fiber (globalDomain R H) e.val c).card : ℝ))) ≤ 2 * μ ^ 2 * (Ω.card : ℝ))
    (hbudget : δ / (q : ℝ) + ((q : ℝ) - 1) * μ ^ 2 ≤ ε * μ) :
    |((globalDomain R (insert e.val H)).card : ℝ) -
      d * (globalDomain R H).card| ≤
      ε * μ * (Ω.card : ℝ) *
        (Fintype.card (LocalVertices V (Finset.univ \ e.val)) : ℝ) := by
  have hu : DiscrepancyOn (R e.val) Ω
      (IsTestUnion (FacePartition.FaceTest (V := V) 1 e) q) d δ := by
    intro B hB hBΩ
    exact hreg B ((FacePartition.faceTest_iff_testUnion hk e B).mpr hB) hBΩ
  have havg := hu.average_discrepancy_le_density_scaled hq hd
    (fiber (globalDomain R H) e.val)
    (fun b => fiber_globalDomain_isFaceTest e hk R H hH b) hΩ hoverlap hbudget
  have heq :
      ((globalDomain R (insert e.val H)).card : ℝ) -
          d * (globalDomain R H).card =
        ∑ b : LocalVertices V (Finset.univ \ e.val),
          discrepancy (R e.val) (fiber (globalDomain R H) e.val b) d := by
    rw [← sum_cast_card_fiber (globalDomain R (insert e.val H)) e.val,
      ← sum_cast_card_fiber (globalDomain R H) e.val,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    simp only [fiber_globalDomain_insert, discrepancy]
  have hM : (0 : ℝ) < Fintype.card (LocalVertices V (Finset.univ \ e.val)) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hm := mul_le_mul_of_nonneg_right havg hM.le
  rw [average, abs_div, abs_of_pos hM, div_mul_cancel₀ _ hM.ne'] at hm
  rw [heq]
  exact hm

end Step

/-- Choose the top tolerance before the lower density; the finite test
count then works for every actual cluster system and admissible insertion.
Only the displayed second-moment overlap estimate remains an input. -/
theorem exists_top_tolerance_for_counting_step {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ μ : ℝ, 0 < μ →
      ∃ q : ℕ, 0 < q ∧
        ∀ (k : ℕ) (I : Type u) [LinearOrder I] [Fintype I]
          (V : I → Type v) [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
          (R : ∀ Y : Finset I, Finset (LocalVertices V Y))
          (H : Finset (Finset I)) (e : Face k I), 0 < k →
          (∀ Y ∈ H, ¬ e.val ⊆ Y) →
          ∀ Ω : Finset (LocalVertices V e.val),
            (∀ b : LocalVertices V (Finset.univ \ e.val),
              fiber (globalDomain R H) e.val b ⊆ Ω) →
            ∀ d : ℝ, d ∈ Set.Icc (0 : ℝ) 1 →
              average (fun b : LocalVertices V (Finset.univ \ e.val) =>
                average (fun c : LocalVertices V (Finset.univ \ e.val) =>
                  ((fiber (globalDomain R H) e.val b ∩
                    fiber (globalDomain R H) e.val c).card : ℝ))) ≤
                      2 * μ ^ 2 * (Ω.card : ℝ) →
              RegularOn (R e.val) Ω (FacePartition.FaceTest q e) d δ →
              |((globalDomain R (insert e.val H)).card : ℝ) -
                d * (globalDomain R H).card| ≤ ε * μ * (Ω.card : ℝ) *
                  (Fintype.card (LocalVertices V (Finset.univ \ e.val)) : ℝ) := by
  obtain ⟨δ, hδ, h⟩ := exists_top_tolerance_for_union_amplification hε
  refine ⟨δ, hδ, fun μ hμ => ?_⟩
  obtain ⟨q, hq, hbudget⟩ := h μ hμ
  refine ⟨q, hq, ?_⟩
  intro k I _ _ V _ _ R H e hk hH Ω hΩ d hd hoverlap hreg
  exact globalDomain_insert_discrepancy_le_of_overlap R H e hk hH Ω hΩ hd hq
    (hreg.discrepancyOn hd hδ.le) hoverlap hbudget

end SingletonTransfer.Regularity.PartiteComplex
