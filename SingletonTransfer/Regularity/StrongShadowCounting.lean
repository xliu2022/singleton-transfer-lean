module

public import SingletonTransfer.Regularity.StrongTopCounting
public import SingletonTransfer.Regularity.ShadowFaces

/-!
# Strong hypergraph counting with the exact shadow exponents

Only the prescribed lower shadow cells are regularized. Singleton
relations are full classes and contribute density one. Isolated vertices
remain in the full assignment volume, and individual top densities may
vary above their common positive floor.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.PartiteComplex

open scoped BigOperators
open LocalVertices

universe u v

attribute [local instance] Classical.propDecidable

private theorem regularOn_univ_at_one
    {A : Type u} [Fintype A] [Nonempty A] [DecidableEq A]
    (test : Finset A → Prop) {η : ℝ} (hη : 0 < η) :
    RegularOn Finset.univ (Finset.univ : Finset A) test 1 η := by
  apply DiscrepancyOn.regularOn (d := 1) (δ := η) ?_ Finset.univ_nonempty hη
  intro B _ _
  simp only [discrepancy, Finset.univ_inter, one_mul, sub_self, abs_zero]
  positivity

variable {I : Type u} [LinearOrder I] [Fintype I] {k : ℕ}

/-- The manuscript's shadow-product lower count, with the top tolerance
chosen before the lower layer densities. No overlap or counting premise
is left in the statement. -/
theorem exists_top_tolerance_for_shadow_counting (F : KGraph k I) (hk : 0 < k)
    {dmin : ℝ} (hdmin : 0 < dmin) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ d : ℕ → ℝ, d 1 = 1 →
      (∀ j ∈ Finset.Icc 2 (k - 1), d j ∈ Set.Ioc (0 : ℝ) 1) →
      ∃ η : ℝ, 0 < η ∧ ∃ Q : ℕ, 0 < Q ∧
        ∀ (V : I → Type v) [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
          (R : ∀ Y : Finset I, Finset (LocalVertices V Y))
          (dtop : Finset I → ℝ),
          (∀ X ∈ F.edges, dtop X ∈ Set.Icc dmin 1) →
          (∀ Y ∈ lowerShadow F, Y.card = 1 → R Y = Finset.univ) →
          (∀ Y ∈ lowerShadow F, 2 ≤ Y.card →
            RegularOn (R Y) (lowerDomain R Y)
              (FacePartition.FaceTest 1 (⟨Y, rfl⟩ : Face Y.card I)) (d Y.card) η) →
          (∀ X ∈ F.edges, RegularOn (R X) (lowerDomain R X)
            (FacePartition.FaceTest Q (⟨X, rfl⟩ : Face X.card I)) (dtop X) δ) →
          (1 / 2 : ℝ) * dmin ^ F.edges.card *
              (∏ j ∈ Finset.Icc 2 (k - 1), d j ^ (shadowFaces F j).card) *
                (Fintype.card (∀ i, V i) : ℝ) ≤
                  (globalDomain R (lowerShadow F ∪ F.edges)).card ∧
          (globalDomain R (lowerShadow F ∪ F.edges)).Nonempty := by
  obtain ⟨δ, hδ, hcount⟩ := exists_top_tolerance_for_strong_counting.{u, v}
    (lowerShadow F) F.edges hk (lowerShadow_positive F) (lowerShadow_downClosed F)
    (lowerShadow_rank F) F.uniform
    (fun _ he _ hYe hY hcard => proper_mem_lowerShadow F he hYe hY hcard) hdmin
  refine ⟨δ, hδ, fun d h1 hd => ?_⟩
  have hd' : ∀ Y ∈ lowerShadow F, d Y.card ∈ Set.Ioc (0 : ℝ) 1 := by
    intro Y hY
    obtain ⟨hpos, hlt, _⟩ := (mem_lowerShadow F Y).mp hY
    by_cases hcard : Y.card = 1
    · rw [hcard, h1]
      exact ⟨by norm_num, le_rfl⟩
    · exact hd Y.card (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  obtain ⟨η, hη, Q, hQ, hspec⟩ := hcount (fun Y => d Y.card) hd'
  refine ⟨η, hη, Q, hQ, ?_⟩
  intro V _ _ R dtop htop hvertices hlow hreg
  have hlow' : ∀ Y ∈ lowerShadow F, RegularOn (R Y) (lowerDomain R Y)
      (FacePartition.FaceTest 1 (⟨Y, rfl⟩ : Face Y.card I)) (d Y.card) η := by
    intro Y hY
    by_cases hcard : Y.card = 1
    · have hdY : d Y.card = 1 := by rw [hcard, h1]
      rw [hvertices Y hY hcard, lowerDomain_eq_univ_of_card_le_one R (by omega), hdY]
      exact regularOn_univ_at_one _ hη
    · have hpos := lowerShadow_positive F Y hY
      exact hlow Y hY (by omega)
  have h := hspec V R dtop htop hlow' hreg
  have hc := h.2.1
  rw [prod_lowerShadow_by_card_from_two F d h1] at hc
  exact ⟨hc, h.2.2⟩

end SingletonTransfer.Regularity.PartiteComplex
